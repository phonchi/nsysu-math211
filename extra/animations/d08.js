/* D08 Shortest paths (CLRS 4e Chapter 22 and Section 23.2):
   d08-bellman-ford: BELLMAN-FORD on Figure 22.4, each pass relaxing the edges in
   the caption's order (t,x) (t,y) (t,z) (x,t) (y,x) (y,z) (z,x) (z,s) (s,t) (s,y),
   then the check of lines 5-7 (returns TRUE); a small graph with a reachable
   negative-weight cycle (returns FALSE; the violating edge and the cycle found by
   following π are highlighted); random graphs without negative cycles
   (weights w(u,v) = c(u,v) + h(u) - h(v) with c > 0, so every cycle is positive).
   d08-dijkstra: DIJKSTRA on Figure 22.6 from s (S black, Q sorted by key), a graph
   with one negative edge where the answer is wrong (final d against δ from
   Bellman-Ford), random graphs with nonnegative weights.
   d08-floyd-warshall: FLOYD-WARSHALL on Figure 23.1 = the graph of Figure 23.4:
   D(k-1) -> D(k) and Π(k-1) -> Π(k) (rule 23.8), every cell for k = 1 and the
   changed cells for k >= 2; a graph with a negative cycle (negative diagonal);
   random graphs.
   Edge sets read off the 4e figure PNGs:
   Fig. 22.4  s>t 6, s>y 7, t>x 5, x>t -2, t>y 8, t>z -4, y>x -3, y>z 9, z>x 7, z>s 2;
   Fig. 22.6  s>t 10, s>y 5, t>x 1, t>y 2, y>t 3, y>x 9, y>z 2, x>z 4, z>x 6, z>s 7;
   Fig. 23.1  1>2 3, 1>3 8, 1>5 -4, 2>4 1, 2>5 7, 3>2 4, 4>1 2, 4>3 -5, 5>4 6. */
(function () {
  'use strict';
  const A = window.A211;
  const SVGNS = 'http://www.w3.org/2000/svg';
  function sv(tag, attrs, text) {
    const e = document.createElementNS(SVGNS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    if (text !== undefined) e.textContent = text;
    return e;
  }
  const MONO = "font-family:'JetBrains Mono',ui-monospace,monospace";
  const SERIF = "font-family:Georgia,'Times New Roman',serif;font-style:italic";
  const pill = (s, cls, st, attrs) => `<span class="pill${cls ? ' ' + cls : ''}"${st ? ` style="${st}"` : ''}${attrs || ''}>${s}</span>`;
  const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  const rint = (n) => Math.floor(Math.random() * n);
  const rr = (lo, hi) => lo + rint(hi - lo + 1);
  const cp = (o) => Object.assign({}, o);
  const wrapMsgs = (F) => { F.forEach((f) => (f.msg = `<span>${f.msg}</span>`)); return F; };
  const legendHtml = (items) => items.map(([sw, t]) => `<span>${sw}${t}</span>`).join('');
  const dot = (fill, stroke) => `<i style="background:${fill};border-color:${stroke || '#888'};border-radius:50%"></i>`;
  const bar = (col, dash) => `<i style="background:transparent;border:0;border-top:3px ${dash ? 'dashed' : 'solid'} ${col};height:0;width:1em;vertical-align:3px"></i>`;
  const fmt = (x) => (x === Infinity ? '∞' : x === null || x === undefined ? '' : x < 0 ? '−' + (-x) : String(x));
  const dstr = (x) => (x === Infinity ? 'inf' : x === null || x === undefined ? '' : String(x));
  const add = (a, w) => (a === Infinity || w === Infinity ? Infinity : a + w);
  const pw = (w) => (w < 0 ? `(${fmt(w)})` : fmt(w));   // "6 + (−4)"
  const TAN = '#fdebd0', BLACK = '#34495e', ORANGE = '#e67e22', BAD = '#f5b7b1';
  const SUP = (t) => `<sup style="font-size:.75em;line-height:0">${t}</sup>`;
  const SUB = (t) => `<sub style="font-size:.75em;line-height:0">${t}</sub>`;

  /* codeView with "_{..}" as a subscript and "^{..}" as a superscript (CLRS d_ij^(k)) */
  function code(host, lines, active) {
    A.codeView(host, lines, active);
    host.querySelectorAll('.ln').forEach((ln) => {
      if (/[_^]\{/.test(ln.innerHTML)) ln.innerHTML = ln.innerHTML.replace(/\^\{([^}]*)\}/g, (m, t) => SUP(t)).replace(/_\{([^}]*)\}/g, (m, t) => SUB(t));
    });
  }

  /* ---------------- weighted digraph drawing ----------------
     G: {V, pos:{id:[x,y]}, nm:{id:'n'|'s'|'e'|'w'}, E:[[u,v,w]], r, bend, lp:{'u>v':[x,y]}, noNames}
     S: {txt, fill, txtFill, ring:{id:colour}, ecls:{'u>v':'pi'|'cyc'}, hot:'u>v', hotKind, data} */
  const EST = {
    base: { s: '#95a5a6', w: 1.6, t: 'var(--ink)' },
    pi: { s: '#2e86c1', w: 3.6, t: '#1f618d' },
    hot: { s: 'var(--warn)', w: 3.6, d: '6 4', t: '#b9770e' },
    bad: { s: 'var(--accent)', w: 4, t: 'var(--accent)' },
    cyc: { s: 'var(--accent)', w: 3.2, d: '7 3', t: 'var(--accent)' },
  };
  function drawWD(svg, G, S) {
    const defs = sv('defs', {});
    Object.keys(EST).forEach((k) => {
      const m = sv('marker', { id: 'd08a-' + k, viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '9', markerHeight: '9',
        markerUnits: 'userSpaceOnUse', orient: 'auto-start-reverse' });
      m.appendChild(sv('path', { d: 'M0,0 L10,5 L0,10 z', style: `fill:${EST[k].s}` }));
      defs.appendChild(m);
    });
    svg.appendChild(defs);
    const R = G.r || 13;
    const has = new Set(G.E.map((e) => e[0] + '>' + e[1]));
    const cx = G.V.reduce((t, v) => t + G.pos[v][0], 0) / G.V.length, cy = G.V.reduce((t, v) => t + G.pos[v][1], 0) / G.V.length;
    const unit = (p, q) => { const dx = q[0] - p[0], dy = q[1] - p[1], L = Math.hypot(dx, dy) || 1; return [dx / L, dy / L]; };
    const low = [], high = [], labels = [];
    // label placement: try points along the edge, keep clear of vertices, names, other labels and the border
    const vb = svg.viewBox.baseVal, VW = vb && vb.width ? vb.width : 300, VH = vb && vb.height ? vb.height : 172;
    const boxes = [];
    if (!G.noNames) G.V.forEach((v) => {
      const [x, y] = G.pos[v], sd = (G.nm && G.nm[v]) || 'n';
      boxes.push(sd === 'n' ? [x, y - R - 9, 10, 13] : sd === 's' ? [x, y + R + 9, 10, 13] : [x + (sd === 'e' ? R + 8 : -R - 8), y, 10, 13]);
    });
    const free = (x, y, w) => x - w / 2 > 1 && x + w / 2 < VW - 1 && y > 7 && y < VH - 6 &&
      !G.V.some((v) => Math.abs(G.pos[v][0] - x) < R + w / 2 + 1 && Math.abs(G.pos[v][1] - y) < R + 7) &&
      !boxes.some(([bx, by, bw, bh]) => Math.abs(bx - x) < (bw + w) / 2 + 1 && Math.abs(by - y) < (bh + 12) / 2);
    G.E.forEach(([u, v, w]) => {
      const k = u + '>' + v;
      let kind = (S.ecls && S.ecls[k]) || 'base';
      if (S.hot === k) kind = S.hotKind || 'hot';
      const st = EST[kind], a = G.pos[u], b = G.pos[v];
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy), nx = -dy / L, ny = dx / L;
      const bend = has.has(v + '>' + u) ? (G.bend || 14) : 0;
      const mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2, c = [mx + nx * bend, my + ny * bend];
      const ua = unit(a, bend ? c : b), ub = unit(b, bend ? c : a);
      const p1 = [a[0] + ua[0] * R, a[1] + ua[1] * R], p2 = [b[0] + ub[0] * (R + 1), b[1] + ub[1] * (R + 1)];
      const d = bend ? `M${p1[0]},${p1[1]} Q${c[0]},${c[1]} ${p2[0]},${p2[1]}` : `M${p1[0]},${p1[1]} L${p2[0]},${p2[1]}`;
      let lx, ly;
      const lw = 7 * fmt(w).length + 2;
      if (G.lp && G.lp[k]) [lx, ly] = G.lp[k];
      else {
        let sx = nx, sy = ny;
        if (bend) { sx *= Math.sign(bend); sy *= Math.sign(bend); }
        else if (sx * (mx - cx) + sy * (my - cy) < 0) { sx = -sx; sy = -sy; }
        const cand = [];
        [1, -1].forEach((side) => {
          if (bend && side < 0) return;   // the other side belongs to the antiparallel twin
          [0.5, 0.38, 0.62, 0.3, 0.7].forEach((t) => {
            const px = bend ? (1 - t) * (1 - t) * a[0] + 2 * (1 - t) * t * c[0] + t * t * b[0] : a[0] + t * dx;
            const py = bend ? (1 - t) * (1 - t) * a[1] + 2 * (1 - t) * t * c[1] + t * t * b[1] : a[1] + t * dy;
            cand.push([px + side * sx * 9, py + side * sy * 9]);
          });
        });
        [lx, ly] = cand.find(([x, y]) => free(x, y, lw)) || cand[0];
      }
      boxes.push([lx, ly, lw, 12]);
      const p = sv('path', { d, class: 'g-edge', 'data-key': k, 'data-cls': kind, 'marker-end': `url(#d08a-${kind})`,
        style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none` });
      (kind === 'base' ? low : high).push(p);
      labels.push(sv('text', { x: lx, y: ly + 4, class: 'elab', 'data-key': k,
        style: `${MONO};font-size:11px;font-weight:700;text-anchor:middle;fill:${st.t};paint-order:stroke;stroke:#fafafa;stroke-width:3px` }, fmt(w)));
    });
    low.concat(high).forEach((p) => svg.appendChild(p));
    G.V.forEach((id) => {
      const [x, y] = G.pos[id];
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': id });
      const dat = S.data && S.data[id];
      if (dat) for (const k in dat) g.setAttribute('data-' + k, dat[k] === null || dat[k] === undefined ? '' : dat[k]);
      const ring = S.ring && S.ring[id];
      g.appendChild(sv('circle', { r: R, style: `fill:${(S.fill && S.fill[id]) || '#fff'};stroke:${ring || 'var(--ink)'};stroke-width:${ring ? 3.4 : 1.6}` }));
      const t = S.txt ? S.txt[id] : id;
      if (t !== undefined && t !== null && t !== '')
        g.appendChild(sv('text', { y: 4, style: `${MONO};font-size:${String(t).length > 2 ? 10.5 : 12}px;font-weight:700;text-anchor:middle;fill:${(S.txtFill && S.txtFill[id]) || 'var(--ink)'}` }, String(t)));
      if (!G.noNames) {
        const side = (G.nm && G.nm[id]) || 'n';
        const nx = side === 'e' ? R + 4 : side === 'w' ? -R - 4 : 0, ny = side === 'n' ? -R - 5 : side === 's' ? R + 13 : 4;
        g.appendChild(sv('text', { x: nx, y: ny, class: 'vname',
          style: `${SERIF};font-size:13px;font-weight:600;fill:var(--accent2);text-anchor:${side === 'e' ? 'start' : side === 'w' ? 'end' : 'middle'}` }, id));
      }
      svg.appendChild(g);
    });
    labels.forEach((l) => svg.appendChild(l));
  }

  /* layout of Figures 22.4 / 22.6 (viewBox 300 x 172) */
  const P5 = { s: [24, 85], t: [112, 30], x: [232, 30], y: [112, 140], z: [232, 140] };
  const NM5 = { s: 'w', t: 'n', x: 'n', y: 's', z: 's' };

  /* random digraph for Chapter 22: s, t, x, y, z (+ r) laid out like the figures,
     every vertex reachable from s. neg: weights c + h(u) - h(v) (no negative cycles). */
  function randomSP(neg) {
    for (let tries = 0; tries < 500; tries++) {
      const six = Math.random() < 0.5;
      const pos = six ? { s: [22, 85], t: [96, 30], x: [196, 30], y: [96, 140], z: [196, 140], r: [272, 85] } : cp(P5);
      const nm = six ? Object.assign({ r: 'n' }, NM5) : cp(NM5);
      const V = Object.keys(pos).sort();
      const pairs = [['s', 't'], ['s', 'y'], ['t', 'x'], ['y', 'z'], ['t', 'y'], ['x', 'z'], Math.random() < 0.5 ? ['t', 'z'] : ['y', 'x']];
      if (six) pairs.push(['x', 'r'], ['z', 'r']);
      const E = [];
      pairs.forEach(([p, q], i) => {
        if (Math.random() < 0.15) return;
        const diag = i === 6;
        if (p === 's') { E.push(Math.random() < 0.85 ? [p, q] : [q, p]); return; }
        if (!diag && Math.random() < 0.18) { E.push([p, q], [q, p]); return; }
        E.push(Math.random() < 0.5 ? [p, q] : [q, p]);
      });
      if (E.length > 10 || E.length < V.length) continue;
      const seen = new Set(['s']), st = ['s'];
      while (st.length) { const u = st.pop(); E.forEach(([a, b]) => { if (a === u && !seen.has(b)) { seen.add(b); st.push(b); } }); }
      if (seen.size < V.length) continue;
      let WE;
      if (neg) {
        const h = {};
        V.forEach((v) => (h[v] = v === 's' ? 0 : rr(-4, 3)));
        WE = E.map(([u, v]) => [u, v, rr(1, 6) + h[u] - h[v]]);
        if (WE.filter((e) => e[2] < 0).length < 2 || WE.some((e) => e[2] > 12 || e[2] < -9)) continue;
      } else WE = E.map(([u, v]) => [u, v, rr(1, 9)]);
      return { key: 'rand', s: 's', V, pos, nm, E: WE };
    }
  }

  const RELAX_CODE = ['RELAX(u, v, w)', '  if v.d > u.d + w(u, v)', '      v.d = u.d + w(u, v)', '      v.π = u'];

  /* ======================= BELLMAN-FORD (CLRS 22.1) ======================= */
  // verbatim CLRS 4e p. 612
  const BF_CODE = [
    'BELLMAN-FORD(G, w, s)',
    '  INITIALIZE-SINGLE-SOURCE(G, s)',
    '  for i = 1 to |G.V| − 1',
    '      for each edge (u, v) ∈ G.E',
    '          RELAX(u, v, w)',
    '  for each edge (u, v) ∈ G.E',
    '      if v.d > u.d + w(u, v)',
    '          return FALSE',
    '  return TRUE',
  ];
  // Figure 22.4, edges in the order of its caption
  const FIG224 = {
    key: 'fig224', s: 's', V: ['s', 't', 'x', 'y', 'z'], pos: P5, nm: NM5, bend: -14,
    E: [['t', 'x', 5], ['t', 'y', 8], ['t', 'z', -4], ['x', 't', -2], ['y', 'x', -3], ['y', 'z', 9], ['z', 'x', 7], ['z', 's', 2], ['s', 't', 6], ['s', 'y', 7]],
    lp: { 'y>x': [211, 69], 't>z': [211, 101], 'z>s': [172, 114] },
  };
  // a negative-weight cycle t -> x -> y -> t (weight 3 - 6 + 2 = -1) reachable from s
  const NEGBF = {
    key: 'neg', s: 's', V: ['s', 't', 'x', 'y'], pos: { s: [30, 85], t: [150, 30], x: [266, 85], y: [150, 140] },
    nm: { s: 'w', t: 'n', x: 'e', y: 's' },
    E: [['t', 'x', 3], ['x', 'y', -6], ['y', 't', 2], ['s', 't', 4], ['s', 'y', 5]],
  };

  function bfFrames(G) {
    const F = [], V = G.V, E = G.E, n = V.length, m = E.length, s = G.s, fig = G.key === 'fig224';
    const d = {}, pi = {};
    let i = 0, e = -1, phase = 'start', inited = false, result = null, hot = null, hotKind = null, cyc = [];
    const snap = (line, rl, msg, o) => F.push(Object.assign({ G, line, rl, msg, d: cp(d), pi: cp(pi), i, e, phase, inited, result, hot, hotKind,
      cyc: cyc.slice(), chg: [], ring: [], passEnd: false }, o || {}));
    V.forEach((v) => { d[v] = null; pi[v] = null; });
    snap(0, [], fig ? 'BELLMAN-FORD(G, w, s) on Figure 22.4. As the caption says, every pass relaxes the edges in the order (t, x), (t, y), (t, z), (x, t), (y, x), (y, z), (z, x), (z, s), (s, t), (s, y).'
      : G.key === 'neg' ? 'BELLMAN-FORD on a graph whose cycle t → x → y → t has weight 3 + (−6) + 2 = −1 and is reachable from s. Edges are relaxed in the listed order.'
        : `BELLMAN-FORD on a random graph with negative edges but no negative cycle (${n} vertices, ${m} edges). Each pass relaxes the edges in the listed order.`);
    V.forEach((v) => { d[v] = Infinity; pi[v] = null; });
    d[s] = 0; inited = true;
    snap(1, [], `Line 1: INITIALIZE-SINGLE-SOURCE(G, ${s}): ${s}.d = 0, every other v.d = ∞, every v.π = NIL${fig ? ' (Fig. 22.4(a))' : ''}. Then |V| − 1 = ${n - 1} passes.`, { chg: V.slice() });
    for (i = 1; i <= n - 1; i++) {
      phase = 'pass';
      const changed = [];
      E.forEach(([u, v, w], idx) => {
        e = idx; hot = u + '>' + v; hotKind = null;
        const lines = idx === 0 ? [2, 3, 4] : [3, 4], nd = add(d[u], w);
        const head = `Pass i = ${i}, edge ${idx + 1} of ${m}: RELAX(${u}, ${v}, w).`;
        if (nd < d[v]) {
          const old = d[v];
          d[v] = nd; pi[v] = u;
          if (!changed.includes(v)) changed.push(v);
          snap(lines, [1, 2, 3], `${head} ${v}.d = ${fmt(old)} > ${u}.d + w(${u}, ${v}) = ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}, so ${v}.d = ${fmt(nd)} and ${v}.π = ${u}.`, { chg: [v], ring: [v] });
        } else if (d[u] === Infinity) {
          snap(lines, [1], `${head} ${u}.d = ∞, so ${u}.d + w(${u}, ${v}) = ∞ and ${v}.d cannot decrease.`);
        } else {
          snap(lines, [1], `${head} ${v}.d = ${fmt(d[v])} ≤ ${u}.d + w(${u}, ${v}) = ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}: no change.`);
        }
      });
      e = -1; hot = null;
      snap(2, [], `After pass ${i}${fig ? ` (Fig. 22.4(${'bcde'[i - 1]}))` : ''}: ${V.map((x) => `${x}.d = ${fmt(d[x])}`).join(', ')}. ` +
        (changed.length ? `Changed in this pass (orange ring): ${changed.join(', ')}.` : 'Nothing changed in this pass.'), { ring: changed, passEnd: true });
    }
    i = n - 1; phase = 'check';
    for (let idx = 0; idx < m; idx++) {
      const [u, v, w] = E[idx], nd = add(d[u], w);
      e = idx; hot = u + '>' + v;
      if (d[v] > nd) {
        hotKind = 'bad'; result = false;
        snap([5, 6, 7], [], `Check ${idx + 1} of ${m}: ${v}.d = ${fmt(d[v])} > ${u}.d + w(${u}, ${v}) = ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}. An edge can still be relaxed after |V| − 1 passes: return FALSE.`, { bad: idx });
        // follow π back from v (with v.π = u) |V| times; that lands on a cycle
        const p2 = cp(pi);
        p2[v] = u;
        let x = v;
        for (let t = 0; t < n && x; t++) x = p2[x];
        if (x) {
          const cv = [x];
          let y = p2[x];
          while (y && y !== x && cv.length <= n) { cv.push(y); y = p2[y]; }
          cv.reverse();   // now in edge direction
          const ce = cv.map((a, j) => [a, cv[(j + 1) % cv.length]]);
          const wt = ce.map(([a, b]) => (E.find((q) => q[0] === a && q[1] === b) || [0, 0, NaN])[2]);
          const tot = wt.reduce((p, q) => p + q, 0);
          if (y === x && tot < 0) {
            cyc = ce.map(([a, b]) => a + '>' + b);
            const c0 = cv.indexOf(cv.slice().sort()[0]), cw = cv.slice(c0).concat(cv.slice(0, c0));
            const ws = cw.map((a, j) => (E.find((q) => q[0] === a && q[1] === cw[(j + 1) % cw.length]))[2]);
            snap([7], [], `Why FALSE: following π back from ${v} (with ${v}.π = ${u}) reaches the cycle ${cw.concat(cw[0]).join(' → ')} of weight ${ws.map(pw).join(' + ')} = ${fmt(tot)} < 0, reachable from ${s}: no shortest paths exist.`, { bad: idx });
          }
        }
        return wrapMsgs(F);
      }
      snap([5, 6], [], `Check ${idx + 1} of ${m}: (${u}, ${v}): ${v}.d = ${fmt(d[v])} ≤ ${u}.d + w(${u}, ${v}) = ${fmt(d[u])}${d[u] === Infinity ? '' : ` + ${pw(w)} = ${fmt(nd)}`}. OK.`);
    }
    result = true; e = -1; hot = null;
    snap(8, [], `No edge can still be relaxed: return TRUE${fig ? ' (Fig. 22.4(e))' : ''}. Every v.d = δ(${s}, v): ${V.map((x) => `${x}:${fmt(d[x])}`).join(' ')}; the blue π edges form a shortest-paths tree.`);
    return wrapMsgs(F);
  }

  A.panels['d08-bellman-ford'] = function (root) {
    root.style.minHeight = '454px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 318px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 22.4, a graph with a negative-weight cycle, or a random graph without negative cycles' });
    pick.append(A.el('option', { value: 'fig224' }, 'Fig. 22.4'), A.el('option', { value: 'neg' }, 'negative cycle'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const passBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, passBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;height:186px;background:transparent;border:0' });
    const elist = A.el('div', { style: `height:3.5em;display:flex;flex-wrap:wrap;align-content:flex-start;gap:2px 3px;overflow:hidden;${MONO};font-size:.8em;margin-top:.1rem` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[bar('#2e86c1'), '(v.π, v)'], [bar('var(--warn)', true), 'RELAX(u, v, w)'], [dot('#fff', ORANGE), 'v.d changed'],
      [bar('var(--accent)'), 'violation / cycle']]);
    left.append(inp, gbox, elist, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.3rem' });
    const c1 = A.el('div'), c2 = A.el('div'), tbox = A.el('div', { style: 'font-size:.88em' });
    side.append(c1, c2, tbox);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 900,
      render: (f) => {
        const G = f.G, S = { fill: {}, txt: {}, ring: {}, ecls: {}, hot: f.hot, hotKind: f.hotKind, data: {} };
        G.V.forEach((x) => {
          S.fill[x] = TAN;
          S.txt[x] = f.inited ? fmt(f.d[x]) : '';
          if (f.pi[x]) S.ecls[f.pi[x] + '>' + x] = 'pi';
          S.data[x] = { d: f.inited ? dstr(f.d[x]) : '', pi: f.pi[x] || '' };
        });
        f.cyc.forEach((k) => (S.ecls[k] = 'cyc'));
        f.ring.forEach((x) => (S.ring[x] = ORANGE));
        const svg = sv('svg', { viewBox: '0 0 300 172', preserveAspectRatio: 'xMidYMid meet' });
        drawWD(svg, G, S);
        gbox.replaceChildren(svg);
        code(c1, BF_CODE, f.line);
        code(c2, RELAX_CODE, f.rl);
        passBox.innerHTML = f.result === true ? 'returned <b style="color:var(--accent3)">TRUE</b>' : f.result === false ? 'returned <b style="color:var(--accent)">FALSE</b>'
          : f.phase === 'pass' ? `pass <b>i = ${f.i}</b> of ${G.V.length - 1}` : f.phase === 'check' ? '<b>check</b> (lines 5–7)' : 'i = –';
        elist.dataset.e = f.e;
        elist.innerHTML = `<b style="color:var(--accent2);margin-right:.15rem;align-self:center">${f.phase === 'check' ? 'check' : 'order'}</b>` + G.E.map(([u, v, w], idx) => {
          const on = idx === f.e, done = f.passEnd || (f.phase !== 'start' && f.e >= 0 && idx < f.e) || (f.result === true);
          const bad = f.bad === idx;
          return pill(`(${u},${v}) ${fmt(w)}`, on && !bad ? 'on' : done && !bad ? 'ok' : '', `margin:0;padding:.02rem .3rem;font-size:.82em;${bad ? `background:${BAD};border-color:var(--accent);font-weight:700` : ''}`, ` data-k="${u}>${v}"`);
        }).join('');
        const cls = {};
        f.chg.forEach((x) => { const j = G.V.indexOf(x); cls['0,' + j] = cls['1,' + j] = 'cur'; });
        A.tableView(tbox, { corner: 'v', cols: G.V, cls,
          rows: [{ head: 'v.d', cells: G.V.map((x) => (f.inited ? fmt(f.d[x]) : null)) }, { head: 'v.π', cells: G.V.map((x) => (f.inited ? f.pi[x] || 'NIL' : null)) }] });
      },
    });
    const run = (G) => st.load(bfFrames(G));
    pick.onchange = () => run(pick.value === 'fig224' ? FIG224 : pick.value === 'neg' ? NEGBF : randomSP(true));
    rnd.onclick = () => { pick.value = 'rand'; run(randomSP(true)); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG224);
  };

  /* ======================= DIJKSTRA (CLRS 22.3) ======================= */
  // verbatim CLRS 4e p. 620
  const DJ_CODE = [
    'DIJKSTRA(G, w, s)',
    '  INITIALIZE-SINGLE-SOURCE(G, s)',
    '  S = ∅',
    '  Q = ∅',
    '  for each vertex u ∈ G.V',
    '      INSERT(Q, u)',
    '  while Q ≠ ∅',
    '      u = EXTRACT-MIN(Q)',
    '      S = S ∪ {u}',
    '      for each vertex v in G.Adj[u]',
    '          RELAX(u, v, w)',
    '          if the call of RELAX decreased v.d',
    '              DECREASE-KEY(Q, v, v.d)',
  ];
  const FIG226 = {
    key: 'fig226', s: 's', V: ['s', 't', 'x', 'y', 'z'], pos: P5, nm: NM5, bend: 14,
    E: [['s', 't', 10], ['s', 'y', 5], ['t', 'x', 1], ['t', 'y', 2], ['x', 'z', 4], ['y', 't', 3], ['y', 'x', 9], ['y', 'z', 2], ['z', 's', 7], ['z', 'x', 6]],
    lp: { 'y>x': [166, 72], 'z>s': [172, 115] },
  };
  // one negative edge (y, t): t leaves Q with t.d = 2 > δ(s, t) = 1, so x keeps 3 > δ(s, x) = 2
  const NEGDJ = {
    key: 'neg', s: 's', V: ['s', 't', 'x', 'y'], pos: { s: [30, 85], t: [140, 30], x: [262, 30], y: [140, 140] },
    nm: { s: 'w', t: 'n', x: 'n', y: 's' },
    E: [['s', 't', 2], ['s', 'y', 5], ['t', 'x', 1], ['y', 't', -4]],
  };
  // reference Bellman-Ford distances (no negative cycles in the presets that use it)
  function bellmanFord(G) {
    const d = {};
    G.V.forEach((v) => (d[v] = Infinity));
    d[G.s] = 0;
    for (let i = 1; i < G.V.length; i++) G.E.forEach(([u, v, w]) => { if (add(d[u], w) < d[v]) d[v] = add(d[u], w); });
    return d;
  }

  function djFrames(G) {
    const F = [], V = G.V, s = G.s, n = V.length, fig = G.key === 'fig226';
    const adj = {};
    V.forEach((v) => (adj[v] = []));
    G.E.forEach(([u, v, w]) => adj[u].push([v, w]));
    V.forEach((v) => adj[v].sort((a, b) => (a[0] < b[0] ? -1 : 1)));
    const d = {}, pi = {}, inQ = {}, S = [];
    let Qmade = false, inited = false, u = null, hot = null, part = 0;
    const snap = (line, rl, msg, o) => F.push(Object.assign({ G, line, rl, msg, d: cp(d), pi: cp(pi), inQ: cp(inQ), S: S.slice(), Qmade, inited, u, hot, chg: [], cmp: null, warn: null }, o || {}));
    const qs = () => { const q = V.filter((x) => inQ[x]).sort((a, b) => d[a] - d[b] || (a < b ? -1 : 1)); return q.length ? q.map((x) => `${x}:${fmt(d[x])}`).join(' ') : '∅'; };
    V.forEach((v) => { d[v] = null; pi[v] = null; inQ[v] = false; });
    snap(0, [], fig ? 'DIJKSTRA(G, w, s) on Figure 22.6 (all weights ≥ 0). Adjacency lists in alphabetical order; EXTRACT-MIN would break ties alphabetically.'
      : G.key === 'neg' ? 'DIJKSTRA on a graph with one negative edge, w(y, t) = −4. CLRS assumes w(u, v) ≥ 0 for every edge; watch what goes wrong.'
        : `DIJKSTRA on a random graph with nonnegative weights (${n} vertices, ${G.E.length} edges). Adjacency lists alphabetical; EXTRACT-MIN breaks ties alphabetically.`);
    V.forEach((v) => (d[v] = Infinity));
    d[s] = 0; inited = true;
    snap(1, [], `Line 1: INITIALIZE-SINGLE-SOURCE(G, ${s}): ${s}.d = 0, every other v.d = ∞, every v.π = NIL.`, { chg: V.slice() });
    V.forEach((v) => (inQ[v] = true));
    Qmade = true;
    snap([2, 3, 4, 5], [], `Lines 2–5: S = ∅, and every vertex is INSERTed into the min-priority queue Q, keyed by v.d${fig ? ' (Fig. 22.6(a))' : ''}. Invariant: Q = V − S.`);
    while (V.some((x) => inQ[x])) {
      const Qv = V.filter((x) => inQ[x]).sort((a, b) => d[a] - d[b] || (a < b ? -1 : 1));
      u = Qv[0];
      const ties = Qv.filter((x) => x !== u && d[x] === d[u]);
      inQ[u] = false; S.push(u); hot = null;
      snap([6, 7, 8], [], `Q ≠ ∅: u = EXTRACT-MIN(Q) = ${u} (${u}.d = ${fmt(d[u])})${ties.length ? `, tie with ${ties.join(', ')} broken alphabetically` : ''}; S = {${S.join(', ')}}. ` +
        (adj[u].length ? `Relax the edges leaving ${u}: Adj[${u}] = ⟨${adj[u].map((a) => a[0]).join(', ')}⟩.` : `Adj[${u}] is empty.`));
      for (const [v, w] of adj[u]) {
        hot = u + '>' + v;
        const nd = add(d[u], w), head = `RELAX(${u}, ${v}, w):`;
        if (nd < d[v]) {
          const old = d[v];
          d[v] = nd; pi[v] = u;
          if (inQ[v]) snap([9, 10, 11, 12], [1, 2, 3], `${head} ${v}.d = ${fmt(old)} > ${u}.d + w(${u}, ${v}) = ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}, so ${v}.d = ${fmt(nd)}, ${v}.π = ${u}; DECREASE-KEY(Q, ${v}, ${fmt(nd)}).`, { chg: [v] });
          else snap([9, 10, 11, 12], [1, 2, 3], `${head} ${v}.d = ${fmt(old)} > ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}, so ${v}.d drops to ${fmt(nd)}, but ${v} is already in S: its edges were relaxed with ${v}.d = ${fmt(old)}. This never happens when all w ≥ 0.`, { chg: [v], warn: v });
        } else {
          snap([9, 10, 11], [1], `${head} ${v}.d = ${fmt(d[v])} ≤ ${u}.d + w(${u}, ${v}) = ${fmt(d[u])} + ${pw(w)} = ${fmt(nd)}: no change${inQ[v] ? '' : ` (${v} ∈ S)`}.`);
        }
      }
      hot = null;
      snap(6, [], `End of iteration ${part + 1}${fig ? ` (Fig. 22.6(${'bcdef'[part]}))` : ''}: S = {${S.join(', ')}}, Q = ${qs()}.` +
        (inQ[u] ? '' : ` ${u}.d = ${fmt(d[u])} is final${G.key === 'neg' ? ' (if all weights were ≥ 0)' : ''}.`), { endIt: true });
      part++;
    }
    u = null;
    snap(6, [], `Q = ∅: the while loop ran |V| = ${n} times. Extraction order ${S.join(', ')}. ${V.map((x) => `${x}.d = ${fmt(d[x])}`).join(', ')}.` +
      (fig ? ' Same as Fig. 22.6(f).' : ''), { done: true });
    if (G.key === 'neg' || G.cmp) {
      const delta = bellmanFord(G), bad = V.filter((x) => d[x] !== delta[x]);
      snap([], [], bad.length ? `Compare with δ(s, v) from BELLMAN-FORD: ${bad.map((x) => `${x}.d = ${fmt(d[x])} ≠ δ(s, ${x}) = ${fmt(delta[x])}`).join(', ')} (red). ` +
        `Path s → y → t → x has weight 5 + (−4) + 1 = 2, but t left Q too early (with t.d = 2).` : 'All d values agree with Bellman-Ford.', { done: true, cmp: delta, bad });
    }
    return wrapMsgs(F);
  }

  A.panels['d08-dijkstra'] = function (root) {
    root.style.minHeight = '454px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 350px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 22.6, a graph with one negative edge, or a random graph with nonnegative weights' });
    pick.append(A.el('option', { value: 'fig226' }, 'Fig. 22.6'), A.el('option', { value: 'neg' }, 'negative edge'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const sBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, sBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;height:160px;background:transparent;border:0' });
    const qrow = A.el('div', { style: `height:1.8em;display:flex;align-items:center;gap:2px;flex-wrap:nowrap;overflow:hidden;${MONO};font-size:.85em` });
    const tbox = A.el('div', { style: 'font-size:.88em' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[dot(BLACK, BLACK), 'in S'], [dot(TAN, '#1a1a2e'), 'in Q'], [dot('#fff', ORANGE), 'u'], [bar('#2e86c1'), '(v.π, v)'], [bar('var(--warn)', true), 'RELAX(u, v, w)']]);
    left.append(inp, gbox, qrow, tbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.3rem' });
    const c1 = A.el('div'), c2 = A.el('div');
    side.append(c1, c2);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = f.G, S = { fill: {}, txt: {}, txtFill: {}, ring: {}, ecls: {}, hot: f.hot, data: {} };
        const inS = new Set(f.S);
        G.V.forEach((x) => {
          S.fill[x] = !f.Qmade ? '#fff' : inS.has(x) ? BLACK : TAN;
          if (inS.has(x)) S.txtFill[x] = '#fff';
          S.txt[x] = f.inited ? fmt(f.d[x]) : '';
          if (f.pi[x]) S.ecls[f.pi[x] + '>' + x] = 'pi';
          S.data[x] = { d: f.inited ? dstr(f.d[x]) : '', pi: f.pi[x] || '', ins: inS.has(x) ? 1 : 0, inq: f.inQ[x] ? 1 : 0 };
        });
        if (f.u) S.ring[f.u] = ORANGE;
        if (f.warn) S.ring[f.warn] = 'var(--accent)';
        if (f.cmp) f.bad.forEach((x) => (S.ring[x] = 'var(--accent)'));
        const svg = sv('svg', { viewBox: '0 0 300 172', preserveAspectRatio: 'xMidYMid meet' });
        drawWD(svg, G, S);
        gbox.replaceChildren(svg);
        code(c1, DJ_CODE, f.line);
        code(c2, RELAX_CODE, f.rl);
        sBox.innerHTML = f.Qmade ? `S = {${f.S.join(',')}}` : 'S: –';
        const Qv = G.V.filter((x) => f.inQ[x]).sort((a, b) => f.d[a] - f.d[b] || (a < b ? -1 : 1));
        qrow.dataset.q = Qv.map((x) => x + ':' + dstr(f.d[x])).join(',');
        qrow.innerHTML = `<b style="color:var(--accent2);margin-right:.3rem;font-style:italic">Q</b>` +
          (!f.Qmade ? '<span class="counter" style="margin:0">not created yet (lines 3–5)</span>'
            : Qv.length ? Qv.map((x, i) => pill(`${x}:${fmt(f.d[x])}`, i === 0 ? 'on' : '', 'margin:0;padding:.02rem .3rem;font-size:.78em')).join('') : '<span>∅</span>') +
          (f.Qmade && Qv.length ? '<span class="counter" style="margin-left:auto;white-space:nowrap">sorted by key v.d</span>' : '');
        const cls = {};
        f.chg.forEach((x) => { const j = G.V.indexOf(x); cls['0,' + j] = cls['1,' + j] = 'cur'; });
        G.V.forEach((x, j) => { if (inS.has(x) && !cls['0,' + j]) cls['0,' + j] = 'done'; });
        const rows = [{ head: 'v.d', cells: G.V.map((x) => (f.inited ? fmt(f.d[x]) : null)) }];
        if (f.cmp) {
          rows.push({ head: 'δ(s, v)', cells: G.V.map((x) => fmt(f.cmp[x])) });
          f.bad.forEach((x) => { const j = G.V.indexOf(x); cls['0,' + j] = cls['1,' + j] = 'cur bad'; });
        } else rows.push({ head: 'v.π', cells: G.V.map((x) => (f.inited ? f.pi[x] || 'NIL' : null)) });
        A.tableView(tbox, { corner: 'v', cols: G.V, cls, rows });
        tbox.querySelectorAll('td.bad').forEach((td) => (td.style.cssText = `background:${BAD};color:var(--accent);font-weight:700`));
      },
    });
    const run = (G) => st.load(djFrames(G));
    pick.onchange = () => run(pick.value === 'fig226' ? FIG226 : pick.value === 'neg' ? NEGDJ : randomSP(false));
    rnd.onclick = () => { pick.value = 'rand'; run(randomSP(false)); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG226);
  };

  /* ======================= FLOYD-WARSHALL (CLRS 23.2) ======================= */
  // verbatim CLRS 4e p. 657
  const FW_CODE = [
    'FLOYD-WARSHALL(W, n)',
    '  D^{(0)} = W',
    '  for k = 1 to n',
    '      let D^{(k)} = (d_{ij}^{(k)}) be a new n × n matrix',
    '      for i = 1 to n',
    '          for j = 1 to n',
    '              d_{ij}^{(k)} = min {d_{ij}^{(k−1)}, d_{ik}^{(k−1)} + d_{kj}^{(k−1)}}',
    '  return D^{(n)}',
  ];
  // Figure 23.1 (the graph of Figure 23.4), positions after the figure (viewBox 220 x 156)
  const P231 = { 1: [20, 61], 2: [110, 16], 3: [200, 62], 4: [161, 135], 5: [61, 135] };
  const FIG231 = {
    key: 'fig234', V: ['1', '2', '3', '4', '5'], pos: P231, r: 11, noNames: true,
    E: [['1', '2', 3], ['1', '3', 8], ['1', '5', -4], ['2', '4', 1], ['2', '5', 7], ['3', '2', 4], ['4', '1', 2], ['4', '3', -5], ['5', '4', 6]],
    lp: { '1>2': [59, 32], '1>3': [166, 71], '1>5': [28, 102], '2>5': [77, 109], '2>4': [156, 109], '4>1': [62, 78], '3>2': [162, 33], '4>3': [192, 103], '5>4': [111, 145] },
  };
  // negative cycle 2 -> 3 -> 4 -> 2 of weight 1 - 3 + 1 = -1
  const NEGFW = {
    key: 'neg', V: ['1', '2', '3', '4'], pos: { 1: [30, 78], 2: [110, 18], 3: [190, 78], 4: [110, 138] }, r: 11, noNames: true,
    E: [['1', '2', 4], ['2', '3', 1], ['3', '4', -3], ['4', '2', 1], ['1', '4', 6]],
  };
  function randomFW() {
    for (let tries = 0; tries < 500; tries++) {
      const n = Math.random() < 0.5 ? 4 : 5;
      const V = [];
      for (let i = 1; i <= n; i++) V.push(String(i));
      const pos = n === 5 ? { 1: [20, 55], 2: [110, 12], 3: [200, 56], 4: [161, 128], 5: [61, 128] } : { 1: [30, 24], 2: [190, 24], 3: [190, 124], 4: [30, 124] };
      const h = {};
      V.forEach((v) => (h[v] = rr(-3, 3)));
      const E = [];
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
        const p = V[i], q = V[j];
        const diag4 = n === 4 && (i + j === 3) && (i === 0 || i === 1);   // 1-3 and 2-4 cross in the square
        if (Math.random() > (diag4 ? 0.3 : 0.6)) continue;
        if (!diag4 && Math.random() < 0.15) E.push([p, q], [q, p]);
        else E.push(Math.random() < 0.5 ? [p, q] : [q, p]);
      }
      if (E.length < n || E.length > 9) continue;
      if (n === 4 && E.some(([a, b]) => (a === '1' && b === '3') || (a === '3' && b === '1')) && E.some(([a, b]) => (a === '2' && b === '4') || (a === '4' && b === '2'))) continue;
      const WE = E.map(([u, v]) => [u, v, rr(1, 6) + h[u] - h[v]]);
      if (!WE.some((e) => e[2] < 0) || WE.some((e) => e[2] > 9 || e[2] < -6)) continue;
      return { key: 'rand', V, pos, r: 11, noNames: true, E: WE };
    }
  }

  function fwFrames(G) {
    const F = [], V = G.V, n = V.length, fig = G.key === 'fig234';
    const W = V.map((a, i) => V.map((b, j) => (i === j ? 0 : Infinity)));
    G.E.forEach(([u, v, w]) => (W[V.indexOf(u)][V.indexOf(v)] = w));
    const P0 = W.map((row, i) => row.map((w, j) => (i === j || w === Infinity ? null : i + 1)));
    let Dp = W, Pp = P0, Dk = null, Pk = null, k = 0;
    const M = (X) => X && X.map((r) => r.slice());
    const snap = (line, mode, msg, o) => F.push(Object.assign({ G, n, k, line, mode, msg, Dp: M(Dp), Pp: M(Pp), Dk: M(Dk), Pk: M(Pk), upto: -1, ci: -1, cj: -1, changed: [] }, o || {}));
    const dij = (i, j, kk) => `d${SUB(`${i}${j}`)}${SUP(`(${kk})`)}`;
    snap(1, 'init', `Line 1: D${SUP('(0)')} = W${fig ? ' for the graph of Figure 23.1 (left: D' + SUP('(0)') + ' and Π' + SUP('(0)') + ' of Figure 23.4)' : ''}. ` +
      `Π${SUP('(0)')} by (23.7): π${SUB('ij')} = i if (i, j) ∈ E, else NIL.`);
    for (k = 1; k <= n; k++) {
      Dk = Dp.map((r) => r.slice()); Pk = Pp.map((r) => r.slice());
      const changed = [];
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
        const via = add(Dp[i][k - 1], Dp[k - 1][j]);
        if (via < Dp[i][j]) { Dk[i][j] = via; Pk[i][j] = Pp[k - 1][j]; changed.push(i * n + j); }
      }
      snap([2, 3], 'startk', `k = ${k}: a new matrix D${SUP(`(${k})`)}. Line 6 reads d${SUB('ij')}, d${SUB(`i${k}`)} (column ${k}) and d${SUB(`${k}j`)} (row ${k}) of D${SUP(`(${k - 1})`)}: ` +
        `may vertex ${k} be an intermediate vertex?`, { changed: [] });
      const cells = k === 1 ? [...Array(n * n).keys()] : changed;
      cells.forEach((idx) => {
        const i = Math.floor(idx / n), j = idx % n, a = Dp[i][j], b = Dp[i][k - 1], c = Dp[k - 1][j], ch = changed.includes(idx);
        const why = ch ? `: shorter through ${k}, so π${SUB(`${i + 1}${j + 1}`)} = π${SUB(`${k}${j + 1}`)}${SUP(`(${k - 1})`)} = ${Pk[i][j]} (23.8).`
          : i === k - 1 || j === k - 1 ? `: row and column ${k} never change (d${SUB(`${k}${k}`)} = 0).` : i === j ? (b === Infinity || c === Infinity ? `: unchanged (no cycle ${i + 1} → ${k} → ${i + 1}).` : `: unchanged (the cycle ${i + 1} → ${k} → ${i + 1} is not negative).`) : ': unchanged, π stays.';
        snap([4, 5, 6], 'cell', `${k > 1 ? 'Next change: ' : ''}i = ${i + 1}, j = ${j + 1}: ${dij(i + 1, j + 1, k)} = min{${fmt(a)}, ${fmt(b)} + ${pw(c)}} = ${fmt(ch ? Dk[i][j] : a)}${why}`,
          { upto: idx, ci: i, cj: j, changed: changed.filter((x) => x <= idx), ch });
      });
      const list = changed.map((x) => `(${Math.floor(x / n) + 1},${x % n + 1})`).join(' ');
      snap(2, 'endk', `D${SUP(`(${k})`)} and Π${SUP(`(${k})`)} complete${fig ? ' (as in Fig. 23.4)' : ''}: ${changed.length ? `${changed.length} entr${changed.length > 1 ? 'ies' : 'y'} changed (green): ${list}.` : 'nothing changed.'}`,
        { upto: n * n - 1, changed });
      if (k < n) { Dp = Dk; Pp = Pk; }
    }
    k = n;
    const negs = V.filter((v, i) => Dk[i][i] < 0);
    snap(7, 'done', negs.length ? `Line 7: return D${SUP(`(${n})`)}. Negative diagonal entries ${negs.map((v) => `d${SUB(v + v)} = ${fmt(Dk[V.indexOf(v)][V.indexOf(v)])}`).join(', ')} (red): vertices on a negative-weight cycle; the matrix is not δ.`
      : `Line 7: return D${SUP(`(${n})`)}: d${SUB('ij')} = δ(i, j) for all i, j${fig ? ' (D' + SUP('(5)') + ', Π' + SUP('(5)') + ' of Fig. 23.4)' : ''}. Row i of Π${SUP(`(${n})`)} is a shortest-paths tree rooted at i. Θ(n${SUP('3')}) time.`,
    { upto: n * n - 1, changed: [], negs });
    return F;
  }

  A.panels['d08-floyd-warshall'] = function (root) {
    root.style.minHeight = '454px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 312px;gap:.7rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .5rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 23.4 (graph of Figure 23.1), a graph with a negative-weight cycle, or a random graph' });
    pick.append(A.el('option', { value: 'fig234' }, 'Fig. 23.4'), A.el('option', { value: 'neg' }, 'negative cycle'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const kBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, kBox);
    const mats = A.el('div', { style: 'display:grid;grid-template-columns:1fr auto 1fr;align-items:center;justify-items:center;gap:.1rem .15rem;margin-top:.2rem' });
    const t1 = A.el('div'), t2 = A.el('div'), t3 = A.el('div'), t4 = A.el('div');
    const arr = () => A.el('div', { style: 'color:var(--muted);font-weight:700' }, '→');
    mats.append(t1, arr(), t2, t3, arr(), t4);
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.2rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([['<i style="background:#f9e79f"></i>', 'cell (i, j)'], ['<i style="background:#d6eaf8"></i>', `d${SUB('ik')}, d${SUB('kj')} (row/column k)`],
      ['<i style="background:#a9dfbf"></i>', 'changed'], [dot(ORANGE, ORANGE), 'k'], [dot('#fff', '#2c3e7a'), 'i'], [dot('#fff', '#c0392b'), 'j']]);
    left.append(inp, mats, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.35rem' });
    const c1 = A.el('div');
    const gbox = A.el('div', { class: 'gcanvas', style: 'height:140px;background:transparent;border:0' });
    side.append(c1, gbox);
    lay.append(left, side);
    root.appendChild(lay);
    const TSTYLE = 'margin:0;font-size:.72em';
    const mat = (host, X, name, kk, cls, upto, nil) => {
      const n = X.length;
      A.tableView(host, { corner: name, cols: X.map((r, j) => String(j + 1)), cls,
        rows: X.map((r, i) => ({ head: String(i + 1), cells: r.map((v, j) => (i * n + j > upto ? null : nil ? (v === null ? 'NIL' : String(v)) : fmt(v))) })) });
      const tb = host.querySelector('table');
      tb.style.cssText = TSTYLE;
      tb.querySelectorAll('th,td').forEach((c) => (c.style.padding = nil ? '.1rem .22rem' : '.1rem .3rem'));
      tb.querySelectorAll('td').forEach((c) => { if (c.textContent === 'NIL') c.style.fontSize = '.8em'; });
      tb.querySelector('th').innerHTML = `${name}${SUP(`(${kk})`)}`;
      tb.dataset.vals = X.map((r) => r.map((v) => (nil ? (v === null ? 'NIL' : v) : dstr(v))).join(',')).join(';');
    };
    const st = new A.Stepper(root, {
      delay: 900,
      render: (f) => {
        const n = f.n, k = f.k, i = f.ci, j = f.cj, kk = k - 1;
        const cp1 = {}, cp2 = {}, cq1 = {}, cq2 = {};
        const key = (a, b) => a + ',' + b;
        if (f.mode === 'startk') for (let t = 0; t < n; t++) { cp1[key(t, kk)] = 'dep'; cp1[key(kk, t)] = 'dep'; }
        if (f.mode === 'cell') {
          cp1[key(i, j)] = 'cur'; cp1[key(i, kk)] = cp1[key(i, kk)] || 'dep'; cp1[key(kk, j)] = cp1[key(kk, j)] || 'dep';
          if (i === kk || j === kk) cp1[key(i, j)] = 'cur';
          cq1[f.ch ? key(kk, j) : key(i, j)] = f.ch ? 'dep' : 'cur';
        }
        f.changed.forEach((x) => { const a = Math.floor(x / n), b = x % n; cp2[key(a, b)] = cq2[key(a, b)] = 'path'; });
        if (f.mode === 'cell' || f.mode === 'endk' || f.mode === 'done') for (let x = 0; x <= f.upto; x++) {
          const a = Math.floor(x / n), b = x % n;
          if (!cp2[key(a, b)]) cp2[key(a, b)] = cq2[key(a, b)] = 'done';
        }
        if (f.mode === 'cell') { cp2[key(i, j)] = f.ch ? 'path' : 'cur'; cq2[key(i, j)] = f.ch ? 'path' : 'cur'; }
        if (f.mode === 'done') (f.negs || []).forEach((v) => { const a = f.G.V.indexOf(v); cp2[key(a, a)] = 'cur bad'; });
        const showK = f.mode !== 'init';
        mat(t1, f.Dp, 'D', f.mode === 'init' ? 0 : kk, cp1, n * n, false);
        mat(t2, showK ? f.Dk : f.Dp, 'D', f.mode === 'init' ? 1 : k, cp2, showK ? f.upto : -1, false);
        mat(t3, f.Pp, 'Π', f.mode === 'init' ? 0 : kk, cq1, n * n, true);
        mat(t4, showK ? f.Pk : f.Pp, 'Π', f.mode === 'init' ? 1 : k, cq2, showK ? f.upto : -1, true);
        t2.querySelectorAll('td.bad').forEach((td) => (td.style.cssText += `;background:${BAD};color:var(--accent);font-weight:700`));
        code(c1, FW_CODE, f.line);
        kBox.innerHTML = f.mode === 'init' ? 'k = –' : f.mode === 'done' ? `done, n = ${n}` : `<b>k = ${k}</b>` + (f.mode === 'cell' ? `, i = ${i + 1}, j = ${j + 1}` : '');
        // small graph: k orange, i blue ring, j red ring
        const G = f.G, S = { fill: {}, ring: {}, txtFill: {}, ecls: {}, data: {} };
        G.V.forEach((v, t) => { S.fill[v] = TAN; S.data[v] = { idx: t + 1 }; });
        if (f.mode === 'startk' || f.mode === 'cell' || f.mode === 'endk') { S.fill[G.V[kk]] = ORANGE; S.txtFill[G.V[kk]] = '#fff'; }
        if (f.mode === 'cell') {
          if (i !== kk) S.ring[G.V[i]] = 'var(--accent2)';
          if (j !== kk) S.ring[G.V[j]] = 'var(--accent)';
          if (f.ch) { const a = G.V[i], b = G.V[kk], c = G.V[j]; S.hot = null; [[a, b], [b, c]].forEach(([p, q]) => { if (G.E.some((e) => e[0] === p && e[1] === q)) S.ecls[p + '>' + q] = 'pi'; }); }
        }
        const svg = sv('svg', { viewBox: '0 0 220 156', preserveAspectRatio: 'xMidYMid meet' });
        drawWD(svg, G, S);
        gbox.replaceChildren(svg);
      },
    });
    const run = (G) => st.load(wrapMsgs(fwFrames(G)));
    pick.onchange = () => run(pick.value === 'fig234' ? FIG231 : pick.value === 'neg' ? NEGFW : randomFW());
    rnd.onclick = () => { pick.value = 'rand'; run(randomFW()); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG231);
  };
})();
