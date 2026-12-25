// Motion Lab 屋内推定アルゴリズム
// CSV 1本から「階・階段・エレベーター・部屋・扉の予測」を推定する。ブラウザでもNode.jsでも動く。
// 座標: 平面は x=ARKitのx, y=−z (gravityAndHeading なら x=東, y=北)。高さ h=ARKitのy。
(function (root) {
  'use strict';
  const P = {
    arStep: 0.1,        // ARKitの間引き間隔(秒)
    stableWin: 1.5,     // 階の判定: この秒数の前後で
    stableRange: 0.25,  //   高さの変化がこれ未満なら「止まっている階」
    levelGap: 1.2,      // 高さの差がこれ以上なら別の階
    levelDwell: 4,      // 階とみなす最低滞在秒数
    elevRate: 0.5,      // エレベーター: 気圧の高さ変化(m/秒)
    elevMove: 0.3,      //   そのときのARKitの水平速度の上限(m/秒)
    elevMin: 2.0,       //   最低移動量(m)
    jumpSpeed: 2.5,     // ARKitの位置がこれ以上の速さで飛んだら追跡の飛び
    tread: 0.22, flightW: 0.8, landing: 0.8, riser: 0.2, // 一般的な階段の寸法
    cell: 0.1, reach: 0.1, // 歩いた範囲 = 軌跡のまわり0.1m(0.1mの格子)
    roomPad: 0.8,       // 部屋 = 歩いた範囲 ± 0.8m
    minSplit: 0.5,      // 分割線の候補は部屋の端から0.5m以上内側
    doorMerge: 0.8,
  };

  // ---------- 読み込み ----------
  function parse(text) {
    const lines = text.split(/\r?\n/);
    const hdr = lines[0].split(',');
    const ix = (n) => hdr.indexOf(n);
    const I = { t: ix('t'), x: ix('x'), y: ix('y'), z: ix('z'), qx: ix('qx'), qy: ix('qy'), qz: ix('qz'), qw: ix('qw'), st: ix('state'), alt: ix('alt'), lab: ix('label') };
    const D = { meta: {}, ar: [], alt: [], marks: [], doors: [], walls: {} };
    let last = -1e9;
    for (let k = 1; k < lines.length; k++) {
      const c = lines[k].split(',');
      const s = c[0];
      if (!s) continue;
      const t = +c[I.t];
      if (s === 'ar') {
        if (t - last < P.arStep) continue;
        last = t;
        D.ar.push({ t, x: +c[I.x], y: -c[I.z], h: +c[I.y], st: c[I.st] || '' });
      } else if (s === 'alt') {
        D.alt.push({ t, a: +c[I.alt] });
      } else if (s === 'mark') {
        D.marks.push({ t, x: +c[I.x], y: -c[I.z], h: +c[I.y], label: c[I.lab] || 'M' });
      } else if (s === 'door') {
        const [id, wh] = (c[I.lab] || '').split(':');
        const [w, hh] = (wh || '').split('x').map(Number);
        D.doors.push({ t, x: +c[I.x], y: -c[I.z], h: +c[I.y], id, w: w || 0.8, hh: hh || 2 });
      } else if (s === 'wall') {
        const parts = (c[I.lab] || '').split(':');
        const id = parts[0];
        if (parts[1] === 'del') { delete D.walls[id]; continue; }
        const [w, hh] = (parts[1] || '').split('x').map(Number);
        const qx = +c[I.qx], qy = +c[I.qy], qz = +c[I.qz], qw = +c[I.qw];
        // 面の横方向 = 回転×(1,0,0)
        const vx = 1 - 2 * (qy * qy + qz * qz), vz = 2 * (qx * qz - qw * qy);
        const n = Math.hypot(vx, vz) || 1;
        D.walls[id] = { t, id, x: +c[I.x], y: -c[I.z], h: +c[I.y], dx: vx / n, dy: -vz / n, w: w || 0, hh: hh || 0, kind: parts[2] || 'none' };
      } else if (s === 'meta') {
        const [k2, v] = (c[I.lab] || '').split('=');
        if (k2) D.meta[k2] = v;
      }
    }
    D.walls = Object.values(D.walls);
    return D;
  }

  // ---------- 小道具 ----------
  const median = (a) => { if (!a.length) return NaN; const s = [...a].sort((p, q) => p - q); const m = s.length >> 1; return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2; };
  const pct = (a, p) => { const s = [...a].sort((u, v) => u - v); return s[Math.min(s.length - 1, Math.max(0, Math.round((s.length - 1) * p)))]; };
  const r2 = (v) => Math.round(v * 100) / 100;
  function interp(series, key, t) {
    if (!series.length) return NaN;
    let lo = 0, hi = series.length - 1;
    if (t <= series[0].t) return series[0][key];
    if (t >= series[hi].t) return series[hi][key];
    while (hi - lo > 1) { const m = (lo + hi) >> 1; if (series[m].t <= t) lo = m; else hi = m; }
    const a = series[lo], b = series[hi], f = (t - a.t) / (b.t - a.t || 1);
    return a[key] + (b[key] - a[key]) * f;
  }
  const medWin = (series, key, t0, t1) => median(series.filter((p) => p.t >= t0 && p.t <= t1).map((p) => p[key]));

  // ---------- 1. 追跡の切れ目とエレベーター ----------
  function findBreaks(D, log) {
    const ar = D.ar, alt = D.alt, out = [];
    // エレベーター: 気圧の高さが速く変わるのに、ARKitはほぼ水平に動かず高さも追いつかない
    if (alt.length > 5) {
      const T = ar.length ? ar[ar.length - 1].t : 0;
      const sec = [];
      for (let t = 2; t < T - 2; t += 1) {
        const br = (interp(alt, 'a', t + 2) - interp(alt, 'a', t - 2)) / 4;
        const hx = interp(ar, 'x', t + 2) - interp(ar, 'x', t - 2), hy = interp(ar, 'y', t + 2) - interp(ar, 'y', t - 2);
        const hv = Math.hypot(hx, hy) / 4;
        const av = (interp(ar, 'h', t + 2) - interp(ar, 'h', t - 2)) / 4;
        if (Math.abs(br) > P.elevRate && hv < P.elevMove && Math.abs(av) < 0.5 * Math.abs(br)) sec.push(t);
      }
      let run = null;
      const flush = () => {
        if (!run) return;
        const t0 = run[0] - 2, t1 = run[1] + 2;
        const d = medWin(alt, 'a', t1, t1 + 4) - medWin(alt, 'a', t0 - 4, t0);
        if (Math.abs(d) >= P.elevMin) {
          const before = ar.filter((p) => p.t >= t0 - 3 && p.t <= t0);
          out.push({ kind: 'elevator', t0, t1, baroDelta: d, x: median(before.map((p) => p.x)), y: median(before.map((p) => p.y)) });
          log.push(`エレベーター: ${t0.toFixed(0)}〜${t1.toFixed(0)}秒に気圧だけが${d > 0 ? '上' : '下'}へ${Math.abs(d).toFixed(1)}m変化し、ARKitの位置はほぼ止まっていた`);
        }
        run = null;
      };
      for (const t of sec) { if (run && t - run[1] <= 2) run[1] = t; else { flush(); run = [t, t]; } }
      flush();
    }
    // ARKitの位置の飛び(追跡が切れて戻った)
    for (let i = 1; i < ar.length; i++) {
      const a = ar[i - 1], b = ar[i], dt = b.t - a.t || 1e-3;
      const v = Math.hypot(b.x - a.x, b.y - a.y, b.h - a.h) / dt;
      if (v > P.jumpSpeed) out.push({ kind: 'jump', t0: a.t, t1: b.t });
    }
    // 近い切れ目はひとまとめ
    out.sort((p, q) => p.t0 - q.t0);
    const merged = [];
    for (const b of out) {
      const m = merged[merged.length - 1];
      if (m && b.t0 - m.t1 < 6) { m.t1 = Math.max(m.t1, b.t1); if (b.kind === 'elevator') Object.assign(m, { ...b, t0: m.t0, t1: m.t1 }); }
      else merged.push({ ...b });
    }
    return merged;
  }

  // ---------- 2. 気圧で補った高さ ----------
  function fuseHeight(D, breaks, log) {
    const ar = D.ar;
    let corr = 0, bi = 0;
    for (const p of ar) p.fh = p.h;
    if (!D.alt.length) return;
    for (const b of breaks) {
      const aB = medWin(ar, 'h', b.t0 - 3, b.t0), aA = medWin(ar, 'h', b.t1, b.t1 + 3);
      const bB = medWin(D.alt, 'a', b.t0 - 4, b.t0), bA = medWin(D.alt, 'a', b.t1, b.t1 + 4);
      const fix = (bA - bB) - (aA - aB);
      b.fix = isFinite(fix) && Math.abs(fix) > 1.0 ? fix : 0;
      if (b.fix) log.push(`高さの補正: ${b.t0.toFixed(0)}〜${b.t1.toFixed(0)}秒の${b.kind === 'elevator' ? 'エレベーター' : '追跡の飛び'}で、ARKitと気圧の差${b.fix.toFixed(1)}mを気圧に合わせた`);
    }
    for (const p of ar) {
      while (bi < breaks.length && p.t > breaks[bi].t1) { corr += breaks[bi].fix || 0; bi++; }
      const b = breaks[bi];
      if (b && p.t >= b.t0 && p.t <= b.t1) {
        // 切れ目の中は気圧の変化でつなぐ
        p.fh = (medWin(ar, 'h', b.t0 - 3, b.t0) + corr) + (interp(D.alt, 'a', p.t) - medWin(D.alt, 'a', b.t0 - 4, b.t0));
        p.gap = b.kind;
      } else p.fh = p.h + corr;
    }
  }

  // ---------- 3. 建物の向き(歩いた向きの90°周期の最頻値) ----------
  function buildingAngle(ar) {
    const bins = new Array(90).fill(0);
    for (let i = 5; i < ar.length; i += 5) {
      const a = ar[i - 5], b = ar[i];
      const dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy);
      if (L < 0.2 || a.gap || b.gap) continue;
      let deg = (Math.atan2(dy, dx) * 180) / Math.PI;
      deg = ((deg % 90) + 90) % 90;
      bins[Math.floor(deg)] += L;
    }
    let best = 0, bv = -1;
    for (let d = 0; d < 90; d++) { let s = 0; for (let k = -3; k <= 3; k++) s += bins[(d + k + 90) % 90] * (4 - Math.abs(k)); if (s > bv) { bv = s; best = d; } }
    let deg = best > 45 ? best - 90 : best;
    return deg;
  }
  function rotator(deg) {
    const c = Math.cos((-deg * Math.PI) / 180), s = Math.sin((-deg * Math.PI) / 180);
    return (o) => { const x = o.x * c - o.y * s, y = o.x * s + o.y * c; o.x = x; o.y = y; if (o.dx !== undefined) { const dx = o.dx * c - o.dy * s, dy = o.dx * s + o.dy * c; o.dx = dx; o.dy = dy; } };
  }

  // ---------- 4. 階 ----------
  function findLevels(ar, log) {
    const stable = [];
    let j0 = 0, j1 = 0;
    for (let i = 0; i < ar.length; i++) {
      const p = ar[i];
      if (p.gap) continue;
      while (ar[j0].t < p.t - P.stableWin) j0++;
      while (j1 < ar.length - 1 && ar[j1 + 1].t <= p.t + P.stableWin) j1++;
      let lo = 1e9, hi = -1e9;
      for (let k = j0; k <= j1; k++) { lo = Math.min(lo, ar[k].fh); hi = Math.max(hi, ar[k].fh); }
      if (hi - lo < P.stableRange) stable.push(p.fh);
    }
    stable.sort((a, b) => a - b);
    const cl = [];
    for (const v of stable) { const c = cl[cl.length - 1]; if (c && v - c[c.length - 1] < P.levelGap) c.push(v); else cl.push([v]); }
    const levels = cl.filter((c) => c.length * P.arStep >= P.levelDwell).map((c) => ({ h: median(c), dwell: c.length * P.arStep }));
    log.push(`階: 高さが${P.stableWin * 2}秒以上ほぼ一定だった高さをまとめ、${P.levelDwell}秒以上いた高さを階とした → ${levels.length}つ`);
    return levels;
  }

  // ---------- 5. 階段 ----------
  function countTurns(e, alongX, len) {
    const u = e.map((p) => (alongX ? p.x : p.y));
    const hyst = Math.max(0.3, 0.35 * len);
    let dir = 0, ext = u[0], turns = 0;
    for (const v of u) {
      if (dir >= 0 && v < ext - hyst) { if (dir > 0) turns++; dir = -1; ext = v; }
      else if (dir <= 0 && v > ext + hyst) { if (dir < 0) turns++; dir = 1; ext = v; }
      else ext = dir >= 0 ? Math.max(ext, v) : Math.min(ext, v);
    }
    return turns;
  }
  function findStairs(ar, levels, log) {
    const near = (h) => levels.some((L) => Math.abs(h - L.h) < 0.35);
    // 階のあいだにいて、高さが変わり続けていて(0.08m/秒以上)、エレベーター中でない点の連続
    const rate = (p) => (interp(ar, 'fh', p.t + 2) - interp(ar, 'fh', p.t - 2)) / 4;
    const eps = [];
    let cur = null;
    for (const p of ar) {
      const inTrans = !p.gap && !near(p.fh) && Math.abs(rate(p)) > 0.08;
      if (inTrans) { if (cur && p.t - cur[cur.length - 1].t < 4) cur.push(p); else { if (cur) eps.push(cur); cur = [p]; } }
    }
    if (cur) eps.push(cur);
    const stairs = [];
    for (const e of eps) {
      const hs = e.map((p) => p.fh);
      const dh = Math.max(...hs) - Math.min(...hs);
      let path = 0; for (let i = 1; i < e.length; i++) path += Math.hypot(e[i].x - e[i - 1].x, e[i].y - e[i - 1].y);
      if (dh < 1.2 || path < 1) continue;
      const xs = e.map((p) => p.x), ys = e.map((p) => p.y);
      const x0 = pct(xs, 0.03), x1 = pct(xs, 0.97), y0 = pct(ys, 0.03), y1 = pct(ys, 0.97);
      const alongX = x1 - x0 >= y1 - y0, len = alongX ? x1 - x0 : y1 - y0;
      // 上りと下りに分け、それぞれで長い辺に沿って向きを変えた回数を数える
      const runs = [];
      let run = [e[0]], d = 0, ext = e[0].fh;
      for (const p of e.slice(1)) {
        if (d >= 0 && p.fh < ext - 1) { if (d > 0) { runs.push(run); run = [run[run.length - 1]]; } d = -1; ext = p.fh; }
        else if (d <= 0 && p.fh > ext + 1) { if (d < 0) { runs.push(run); run = [run[run.length - 1]]; } d = 1; ext = p.fh; }
        else ext = d >= 0 ? Math.max(ext, p.fh) : Math.min(ext, p.fh);
        run.push(p);
      }
      runs.push(run);
      const rs = runs.map((r) => { const h = r.map((p) => p.fh); return { dh: Math.max(...h) - Math.min(...h), turns: countTurns(r, alongX, len), up: r[r.length - 1].fh > r[0].fh }; });
      stairs.push({ t0: e[0].t, t1: e[e.length - 1].t, x0, x1, y0, y1, alongX, h0: Math.min(...hs), h1: Math.max(...hs), dh, runs: rs, turns: Math.max(...rs.map((r) => r.turns)), pts: e });
    }
    // 重なる階段は同じ階段室
    const rooms = [];
    for (const s of stairs) {
      const r = rooms.find((q) => !(s.x1 < q.x0 - 1 || s.x0 > q.x1 + 1 || s.y1 < q.y0 - 1 || s.y0 > q.y1 + 1));
      if (r) { r.x0 = Math.min(r.x0, s.x0); r.x1 = Math.max(r.x1, s.x1); r.y0 = Math.min(r.y0, s.y0); r.y1 = Math.max(r.y1, s.y1); r.h0 = Math.min(r.h0, s.h0); r.h1 = Math.max(r.h1, s.h1); r.passes.push(s); }
      else rooms.push({ x0: s.x0, x1: s.x1, y0: s.y0, y1: s.y1, h0: s.h0, h1: s.h1, passes: [s] });
    }
    return rooms;
  }

  function floorHeight(levels, stairs, log) {
    const hs = levels.map((l) => l.h).sort((a, b) => a - b);
    const diffs = [];
    for (let i = 1; i < hs.length; i++) diffs.push(hs[i] - hs[i - 1]);
    const ok = diffs.filter((d) => d > 2.3 && d < 5.5);
    if (ok.length) { const v = Math.min(...ok); log.push(`階の高さ: 隣り合う階の差から ${v.toFixed(2)}m`); return { FH: v, src: '隣り合う階の高さの差' }; }
    // 折り返し階段: 1階ぶん = 2本の段 = 折り返し2回
    let best = null;
    for (const r of stairs) for (const s of r.passes) for (const u of s.runs) {
      const fl = Math.round((u.turns + 1) / 2); // 折り返し階段は1階ぶんで段2本・向きの変化2回
      if (u.turns >= 1) { const v = u.dh / fl; if (v > 2.3 && v < 6 && (!best || u.dh > best.dh)) best = { FH: v, dh: u.dh, turns: u.turns, fl }; }
    }
    if (best) { log.push(`階の高さ: 階段で向きを${best.turns}回変えながら${best.dh.toFixed(1)}m移動 → 折り返し階段なら${best.fl}階分、1階あたり${best.FH.toFixed(2)}m`); return { FH: best.FH, src: `階段の折り返し${best.turns}回と高さ${best.dh.toFixed(1)}m` }; }
    log.push('階の高さ: 手がかりがないので3.0mと仮定');
    return { FH: 3.0, src: '仮定' };
  }

  function shapeStairs(stairs, FH, log) {
    const minRun = (Math.round(FH / P.riser) / 2 - 1) * P.tread; // 片側の段の長さ
    for (const r of stairs) {
      const alongX = r.x1 - r.x0 >= r.y1 - r.y0;
      // 幅: 段2本ぶん以上
      const wMin = 2 * P.flightW;
      if (alongX && r.y1 - r.y0 < wMin) { const c = (r.y0 + r.y1) / 2; r.y0 = c - wMin / 2; r.y1 = c + wMin / 2; }
      if (!alongX && r.x1 - r.x0 < wMin) { const c = (r.x0 + r.x1) / 2; r.x0 = c - wMin / 2; r.x1 = c + wMin / 2; }
      // 長さ: 踊り場 + 段の長さ以上。足りなければ踊り場と反対側へ伸ばす
      const L = alongX ? r.x1 - r.x0 : r.y1 - r.y0, need = minRun + P.landing;
      const all = r.passes.flatMap((s) => s.pts);
      const hmid = (r.h0 + r.h1) / 2;
      const mid = all.filter((p) => Math.abs(((p.fh - r.h0) % FH) - FH / 2) < FH * 0.15 || Math.abs(p.fh - hmid) < FH * 0.15);
      const lo = alongX ? r.x0 : r.y0, hi = alongX ? r.x1 : r.y1;
      const um = median(mid.map((p) => (alongX ? p.x : p.y)));
      const landingAtLo = isFinite(um) ? um - lo < hi - um : true;
      r.extended = 0;
      if (L < need) {
        r.extended = need - L;
        if (alongX) { if (landingAtLo) r.x1 = r.x0 + need; else r.x0 = r.x1 - need; }
        else { if (landingAtLo) r.y1 = r.y0 + need; else r.y0 = r.y1 - need; }
      }
      r.alongX = alongX; r.landingAtLo = landingAtLo;
      r.floors = Math.max(1, Math.round((r.h1 - r.h0) / FH));
      r.turns = r.passes.reduce((s, p) => Math.max(s, p.turns), 0);
      r.w = r2(r.x1 - r.x0); r.d = r2(r.y1 - r.y0);
      log.push(`階段: ${r.passes.map((s) => `${s.t0.toFixed(0)}〜${s.t1.toFixed(0)}秒`).join('・')}に階のあいだを移動。範囲 ${r.w}×${r.d}m、高さ${(r.h1 - r.h0).toFixed(1)}m(約${r.floors}階分)、向きの変化${r.turns}回 → 折り返し階段${r.extended ? `。段の長さが足りないので一般的な寸法(踏面${P.tread * 100}cm)で${r.extended.toFixed(1)}m延長` : ''}`);
      delete r.passes;
    }
    return stairs;
  }

  // ---------- 6. 部屋(扉マークで区切った歩行範囲を縦横の線で分ける) ----------
  function cellsOf(points) {
    const C = new Map(), k = P.cell, R = Math.ceil(P.reach / k);
    for (const p of points) {
      const ci = Math.round(p.x / k), cj = Math.round(p.y / k);
      for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) {
        if ((a * a + b * b) * k * k > P.reach * P.reach) continue;
        C.set((ci + a) + ',' + (cj + b), [(ci + a) * k, (cj + b) * k]);
      }
    }
    return C;
  }
  function rooms(fl, pts, marks, log) {
    // 扉マークで軌跡を区切る
    const segs = [];
    let cur = [], mi = 0;
    const ms = marks.slice().sort((a, b) => a.t - b.t);
    for (const p of pts) {
      if (cur.length && p.t - cur[cur.length - 1].t > 3) { segs.push(cur); cur = []; }
      while (mi < ms.length && ms[mi].t <= p.t) { if (cur.length) segs.push(cur); cur = []; mi++; }
      cur.push(p);
    }
    if (cur.length) segs.push(cur);
    const S = segs.filter((s) => s.length >= 5).map((s) => ({ pts: s, cells: cellsOf(s) }));
    if (!S.length) return { rooms: [], pred: [], bounds: null };
    // 半分以上重なる区間は同じ部屋
    const par = S.map((_, i) => i), f = (i) => (par[i] === i ? i : (par[i] = f(par[i])));
    for (let i = 0; i < S.length; i++) for (let j = i + 1; j < S.length; j++) {
      let n = 0; for (const key of S[i].cells.keys()) if (S[j].cells.has(key)) n++;
      if (n / Math.min(S[i].cells.size, S[j].cells.size) > 0.5) par[f(j)] = f(i);
    }
    const G = new Map();
    S.forEach((s, i) => { const r = f(i); if (!G.has(r)) G.set(r, { cells: new Map(), pts: [] }); const g = G.get(r); for (const [k2, v] of s.cells) g.cells.set(k2, v); g.pts.push(...s.pts); });
    const groups = [...G.values()].map((g) => {
      const c = [...g.cells.values()];
      const xs = c.map((v) => v[0]), ys = c.map((v) => v[1]);
      return { c, area: c.length * P.cell * P.cell, bb: [Math.min(...xs), Math.min(...ys), Math.max(...xs), Math.max(...ys)], t: g.pts[0].t };
    }).filter((g) => g.area > 0.4);
    if (!groups.length) return { rooms: [], pred: [], bounds: null };
    const all = groups.flatMap((g) => g.c);
    const B = [Math.min(...all.map((v) => v[0])) - 0.3, Math.min(...all.map((v) => v[1])) - 0.3, Math.max(...all.map((v) => v[0])) + 0.3, Math.max(...all.map((v) => v[1])) + 0.3];
    const A2 = P.cell * P.cell;
    function part(rect, ids) {
      if (ids.length <= 1) return [{ rect, ids }];
      let best = null;
      for (const ax of [0, 1]) {
        const lo = rect[ax], hi = rect[ax + 2];
        for (let c = lo + P.minSplit; c <= hi - P.minSplit + 1e-9; c += 0.1) {
          const L = [], Rr = []; let cost = 0, lmax = -1e9, rmin = 1e9;
          for (const i of ids) {
            let a = 0, b = 0;
            for (const v of groups[i].c) { if (v[0] < rect[0] || v[0] > rect[2] || v[1] < rect[1] || v[1] > rect[3]) continue; if (v[ax] < c) a++; else b++; }
            if (a >= b) { L.push(i); lmax = Math.max(lmax, groups[i].bb[ax + 2]); } else { Rr.push(i); rmin = Math.min(rmin, groups[i].bb[ax]); }
            cost += Math.min(a, b) * A2;
          }
          if (!L.length || !Rr.length) continue;
          const near = Math.min(9, ...marks.map((m) => Math.abs(c - (ax ? m.y : m.x))));
          const gap = lmax < rmin ? Math.abs(c - (lmax + rmin) / 2) : 0;
          const A = ax ? [rect[0], rect[1], rect[2], c] : [rect[0], rect[1], c, rect[3]];
          const Bq = ax ? [rect[0], c, rect[2], rect[3]] : [c, rect[1], rect[2], rect[3]];
          let thin = 0; for (const q of [A, Bq]) for (const d of [q[2] - q[0], q[3] - q[1]]) if (d < 1.2) thin += 1;
          const score = cost + 0.3 * Math.min(near, 1) + 0.15 * gap + thin;
          if (!best || score < best.score) best = { score, A, B: Bq, L, Rr };
        }
      }
      if (!best) return [{ rect, ids }];
      return part(best.A, best.L).concat(part(best.B, best.Rr));
    }
    const leaves = part(B, groups.map((_, i) => i));
    const R = [];
    for (const lf of leaves) {
      const g = lf.ids.map((i) => groups[i]);
      const bb = [Math.min(...g.map((q) => q.bb[0])), Math.min(...g.map((q) => q.bb[1])), Math.max(...g.map((q) => q.bb[2])), Math.max(...g.map((q) => q.bb[3]))];
      const r = [Math.max(lf.rect[0], bb[0] - P.roomPad), Math.max(lf.rect[1], bb[1] - P.roomPad), Math.min(lf.rect[2], bb[2] + P.roomPad), Math.min(lf.rect[3], bb[3] + P.roomPad)];
      if (r[2] - r[0] < 0.3 || r[3] - r[1] < 0.3) continue;
      const walked = g.reduce((s, q) => s + q.area, 0);
      R.push({ rect: r.map(r2), leaf: lf.rect.map(r2), walked: r2(walked), area: r2((r[2] - r[0]) * (r[3] - r[1])), kind: walked < 2 ? '通路' : '部屋', t: Math.min(...g.map((q) => q.t)) });
    }
    R.sort((a, b) => b.area - a.area);
    R.forEach((r, i) => { r.name = `${fl}-${String.fromCharCode(65 + i)}`; r.marks = marks.filter((m) => m.x > r.rect[0] - 0.35 && m.x < r.rect[2] + 0.35 && m.y > r.rect[1] - 0.35 && m.y < r.rect[3] + 0.35).map((m) => m.label); });
    // 扉の予測: 軌跡が部屋の境界をまたいだところ
    const inR = (p) => R.findIndex((r) => p.x >= r.rect[0] - 0.02 && p.x <= r.rect[2] + 0.02 && p.y >= r.rect[1] - 0.02 && p.y <= r.rect[3] + 0.02);
    const cross = [];
    let prev = null;
    for (const p of pts) {
      const i = inR(p);
      if (i < 0) continue;
      if (prev && prev.i !== i && p.t - prev.p.t < 1.5) {
        const a = R[prev.i].rect, b = R[i].rect;
        // 共有する辺
        let e = null;
        for (const ax of [0, 1]) for (const [u, v] of [[a[ax + 2], b[ax]], [a[ax], b[ax + 2]]]) if (Math.abs(u - v) < 0.05) {
          const o = 1 - ax, s0 = Math.max(a[o], b[o]), s1 = Math.min(a[o + 2], b[o + 2]);
          if (s1 - s0 >= 0.3) e = { ax, at: u, s0, s1 };
        }
        if (e) {
          const mx = (p.x + prev.p.x) / 2, my = (p.y + prev.p.y) / 2;
          const along = Math.min(e.s1 - 0.4, Math.max(e.s0 + 0.4, e.ax ? mx : my));
          cross.push({ t: p.t, x: e.ax ? along : e.at, y: e.ax ? e.at : along, vert: e.ax === 0, a: R[prev.i].name, b: R[i].name });
        }
      }
      prev = { i, p };
    }
    const pred = [];
    for (const c of cross) {
      const d = pred.find((q) => new Set([q.a, q.b, c.a, c.b]).size === 2 && Math.hypot(q.x - c.x, q.y - c.y) < P.doorMerge);
      if (d) { d.n++; d.xs.push(c.x); d.ys.push(c.y); } else pred.push({ ...c, n: 1, xs: [c.x], ys: [c.y] });
    }
    for (const d of pred) {
      if (d.vert) d.y = r2(median(d.ys)); else d.x = r2(median(d.xs));
      d.x = r2(d.x); d.y = r2(d.y);
      const m = marks.length ? marks.reduce((b, q) => (Math.hypot(q.x - d.x, q.y - d.y) < Math.hypot(b.x - d.x, b.y - d.y) ? q : b)) : null;
      d.near = m ? m.label : null; d.dist = m ? r2(Math.hypot(m.x - d.x, m.y - d.y)) : null;
      delete d.xs; delete d.ys;
    }
    pred.forEach((d, i) => { d.name = `${fl}-P${i + 1}`; });
    log.push(`${fl}: 扉マーク${marks.length}個で軌跡を${S.length}区間に分け、重なる区間をまとめて${groups.length}つの歩行範囲に。縦横の線で分けて部屋${R.length}つ、境界をまたいだ場所から扉${pred.length}か所を予測`);
    return { rooms: R, pred, bounds: B.map(r2) };
  }

  // ---------- 全体 ----------
  function estimate(text) {
    const D = typeof text === 'string' ? parse(text) : text;
    const log = [];
    if (D.ar.length < 20) throw new Error('ARKitの位置(ar行)がほとんどありません');
    const breaks = findBreaks(D, log);
    fuseHeight(D, breaks, log);
    const ar = D.ar;
    // 建物の向きにそろえる
    const deg = buildingAngle(ar);
    const rot = rotator(deg);
    [...ar, ...D.marks, ...D.doors, ...D.walls].forEach(rot);
    breaks.forEach((b) => { if (b.kind === 'elevator') rot(b); });
    log.unshift(`向き: 歩いた方向の多くが直角にそろう角度(${deg}°)だけ回して、壁が縦横になるようにした`);
    const levels0 = findLevels(ar, log);
    const stairs = findStairs(ar, levels0, log);
    const fh = floorHeight(levels0, stairs, log);
    const FH = fh.FH;
    shapeStairs(stairs, FH, log);
    // 階に名前を付ける(開始した階 = 0)
    const startH = median(ar.slice(0, 30).map((p) => p.fh));
    const levels = levels0.map((L) => ({ ...L, n: Math.round((L.h - startH) / FH) }));
    const uniq = new Map();
    for (const L of levels) { const u = uniq.get(L.n); if (!u || L.dwell > u.dwell) uniq.set(L.n, L); }
    const lv = [...uniq.values()].sort((a, b) => b.n - a.n).map((L) => ({ n: L.n, h: r2(L.h), dwell: r2(L.dwell), name: L.n === 0 ? '開始階' : `開始階${L.n > 0 ? '+' : '−'}${Math.abs(L.n)}` }));
    const floorOf = (h) => { let b = null; for (const L of lv) if (Math.abs(h - L.h) < Math.max(0.6, FH * 0.25) && (!b || Math.abs(h - L.h) < Math.abs(h - b.h))) b = L; return b ? b.name : null; };
    const fhAt = (t) => interp(ar, 'fh', t);
    const corrAt = (t) => interp(ar, 'fh', t) - interp(ar, 'h', t); // 気圧で補った分
    for (const p of ar) p.fl = p.gap ? null : floorOf(p.fh);
    for (const m of D.marks) m.fl = floorOf(fhAt(m.t));
    for (const d of D.doors) d.fl = floorOf(fhAt(d.t));
    for (const w of D.walls) w.fl = floorOf(fhAt(w.t));
    const elevators = breaks.filter((b) => b.kind === 'elevator').map((b) => {
      const h0 = fhAt(b.t0 - 1), h1 = fhAt(b.t1 + 1);
      return { x: r2(b.x), y: r2(b.y), t0: r2(b.t0), t1: r2(b.t1), h0: r2(Math.min(h0, h1)), h1: r2(Math.max(h0, h1)), from: floorOf(h0), to: floorOf(h1), size: 1.8 };
    });
    const floors = {};
    for (const L of lv) {
      const pts = ar.filter((p) => p.fl === L.name);
      floors[L.name] = rooms(L.name, pts, D.marks.filter((m) => m.fl === L.name), log);
    }
    return {
      params: P, meta: D.meta, angle: deg, FH: r2(FH), fhSrc: fh.src, levels: lv,
      pts: ar.map((p) => [r2(p.t), r2(p.x), r2(p.y), r2(p.fh), p.fl, p.gap ? 1 : 0]),
      marks: D.marks.map((m) => ({ label: m.label, t: r2(m.t), x: r2(m.x), y: r2(m.y), h: r2(fhAt(m.t)), fl: m.fl })),
      doors: dedupDoors(D.doors.map((d) => ({ ...d, h: d.h + corrAt(d.t) }))),
      walls: D.walls.map((w) => ({ id: w.id, x: r2(w.x), y: r2(w.y), h: r2(w.h + corrAt(w.t)), dx: r2(w.dx), dy: r2(w.dy), w: w.w, hh: w.hh, kind: w.kind, fl: w.fl })),
      stairs: stairs.map((s) => ({ x0: r2(s.x0), x1: r2(s.x1), y0: r2(s.y0), y1: r2(s.y1), h0: r2(s.h0), h1: r2(s.h1), floors: s.floors, turns: s.turns, alongX: s.alongX, landingAtLo: s.landingAtLo, extended: r2(s.extended), w: s.w, d: s.d })),
      elevators, floors, log, duration: r2(ar[ar.length - 1].t),
    };
  }
  function dedupDoors(ds) {
    const m = new Map();
    for (const d of ds) m.set(d.id, d); // 同じIDは最後の値
    return [...m.values()].map((d) => ({ id: d.id, x: r2(d.x), y: r2(d.y), h: r2(d.h), w: d.w, hh: d.hh, fl: d.fl }));
  }

  const api = { estimate, parse, params: P };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.MotionEstimate = api;
})(typeof window !== 'undefined' ? window : globalThis);
