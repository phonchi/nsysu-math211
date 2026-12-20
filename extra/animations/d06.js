/* D06 Elementary graph algorithms (CLRS 4e Chapter 20):
   BFS(G, s) on the undirected graph of Figure 20.3 (20.2), on Figure 20.2(a)
   from vertex 3 (Exercise 20.2-1) and on random connected graphs;
   DFS(G) / DFS-VISIT with timestamps, the recursion stack and the edge
   classes T/B/F/C on Figures 20.4 and 20.5 (20.3), ending with the
   parenthesis structure of Figure 20.5(b);
   STRONGLY-CONNECTED-COMPONENTS on Figure 20.9 (20.5): DFS on G, G^T,
   DFS on G^T in decreasing u.f, and the component graph G^SCC.
   Edge sets were read off the figures in the 4e PDF (pp. 557, 566, 568, 577):
   Fig. 20.3  r-s r-t r-w s-u s-v t-u u-y v-w v-y w-x w-z x-y x-z;
   Fig. 20.4  = Fig. 20.2 relabelled 1..6 -> u..z;
   Fig. 20.9  a>b b>c b>e b>f c>d c>g d>c d>h e>a e>f f>g g>f g>h h>h. */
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
  const pill = (s, cls, st) => `<span class="pill${cls ? ' ' + cls : ''}"${st ? ` style="${st}"` : ''}>${s}</span>`;
  const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  const wrapMsgs = (F) => { F.forEach((f) => (f.msg = `<span>${f.msg}</span>`)); return F; };
  const seq = (xs) => `⟨${xs.join(', ')}⟩`;

  /* codeView with "^{T}" set as a superscript (CLRS writes G^T) */
  function code(host, lines, active) {
    A.codeView(host, lines, active);
    host.querySelectorAll('.ln').forEach((ln) => {
      if (ln.innerHTML.indexOf('^{') >= 0) ln.innerHTML = ln.innerHTML.replace(/\^\{([^}]*)\}/g, '<sup style="font-size:.75em;line-height:0">$1</sup>');
    });
  }

  /* ---------------- graph drawing ----------------
     G: {V, pos:{id:[x,y]}, nm:{id:'n'|'s'|'e'|'w'}, E:[[u,v]], directed, shape:'circle'|'ellipse', r | rx, ry}
     S: {fill, txt, txtFill, ring:{id:colour}, ecls:{key:'T'|'B'|'F'|'C'|'tree'|'faint'}, elab:{key:'T'}, hot:key, data:{id:{...}}} */
  const EST = {
    base: { s: '#95a5a6', w: 1.8 },
    faint: { s: '#d5d8dc', w: 1.5 },
    tree: { s: '#27ae60', w: 3.5 },
    T: { s: '#27ae60', w: 3.5 },
    B: { s: 'var(--purple)', w: 2.5, d: '5 3' },
    F: { s: 'var(--accent2)', w: 2.5, d: '8 3' },
    C: { s: 'var(--accent)', w: 2, d: '2 3' },
    hot: { s: 'var(--warn)', w: 3.5, d: '6 4' },
  };
  const ekey = (G, u, v) => (G.directed ? `${u}>${v}` : (u < v ? `${u}-${v}` : `${v}-${u}`));

  function drawGraph(svg, G, S) {
    const defs = sv('defs', {});
    Object.keys(EST).forEach((k) => {
      const m = sv('marker', { id: 'd06a-' + k, viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '9', markerHeight: '9',
        markerUnits: 'userSpaceOnUse', orient: 'auto-start-reverse' });
      m.appendChild(sv('path', { d: 'M0,0 L10,5 L0,10 z', style: `fill:${EST[k].s}` }));
      defs.appendChild(m);
    });
    svg.appendChild(defs);
    const ell = G.shape === 'ellipse', rx = ell ? G.rx : G.r, ry = ell ? G.ry : G.r;
    const trim = (p, q, extra) => {   // point on the boundary of p's shape towards q
      const dx = q[0] - p[0], dy = q[1] - p[1], L = Math.hypot(dx, dy) || 1, ux = dx / L, uy = dy / L;
      const t = 1 / Math.sqrt((ux / rx) ** 2 + (uy / ry) ** 2) + (extra || 0);
      return [p[0] + ux * t, p[1] + uy * t];
    };
    const has = new Set(G.E.map(([u, v]) => u + '>' + v));
    const labels = [];
    G.E.forEach(([u, v]) => {
      const k = ekey(G, u, v);
      let kind = (S.ecls && S.ecls[k]) || 'base';
      if (S.hot === k) kind = 'hot';
      const st = EST[kind];
      let d, lx, ly;
      const a = G.pos[u], b = G.pos[v];
      if (u === v) {   // self-loop on the right of the vertex
        const x = a[0], y = a[1];
        d = `M${x + rx * 0.75},${y - ry * 0.66} C${x + rx + 26},${y - 22} ${x + rx + 26},${y + 22} ${x + rx * 0.75 + 2},${y + ry * 0.66 + 1}`;
        lx = x + rx + 26; ly = y - 14;
      } else {
        const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy), nx = -dy / L, ny = dx / L;
        const bend = G.directed && has.has(v + '>' + u) ? 16 : 0;   // antiparallel pair: one arc each side
        const c = [(a[0] + b[0]) / 2 + nx * bend, (a[1] + b[1]) / 2 + ny * bend];
        const p1 = trim(a, bend ? c : b), p2 = trim(b, bend ? c : a, G.directed ? 1 : 0);
        d = bend ? `M${p1[0]},${p1[1]} Q${c[0]},${c[1]} ${p2[0]},${p2[1]}` : `M${p1[0]},${p1[1]} L${p2[0]},${p2[1]}`;
        const off = bend ? 0.5 * bend + 9 : 9;
        lx = (a[0] + b[0]) / 2 + nx * off; ly = (a[1] + b[1]) / 2 + ny * off;
        if (G.lab && G.lab[u + '>' + v]) { lx += G.lab[u + '>' + v][0]; ly += G.lab[u + '>' + v][1]; }
      }
      const p = sv('path', { d, class: 'g-edge', 'data-key': k, 'data-cls': kind,
        style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none` });
      if (G.directed) p.setAttribute('marker-end', `url(#d06a-${kind})`);
      svg.appendChild(p);
      const lab = S.elab && S.elab[k];
      if (lab) labels.push(sv('text', { x: lx, y: ly + 4, class: 'elab', 'data-key': k,
        style: `${MONO};font-size:11px;font-weight:700;text-anchor:middle;fill:${EST[lab].s};paint-order:stroke;stroke:#fafafa;stroke-width:3px` }, lab));
    });
    G.V.forEach((id) => {
      const [x, y] = G.pos[id];
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': id });
      const dat = S.data && S.data[id];
      if (dat) for (const k in dat) g.setAttribute('data-' + k, dat[k] === null || dat[k] === undefined ? '' : dat[k]);
      const fill = (S.fill && S.fill[id]) || '#fff';
      const ring = S.ring && S.ring[id];
      const shapeSt = `fill:${fill};stroke:${ring || 'var(--ink)'};stroke-width:${ring ? 3.2 : 1.8}`;
      g.appendChild(ell ? sv('ellipse', { rx, ry, style: shapeSt }) : sv('circle', { r: rx, style: shapeSt }));
      const t = S.txt && S.txt[id];
      if (t !== undefined && t !== null && t !== '')
        g.appendChild(sv('text', { y: 4, style: `${MONO};font-size:${ell ? 10.5 : 12}px;font-weight:700;text-anchor:middle;fill:${(S.txtFill && S.txtFill[id]) || 'var(--ink)'}` }, String(t)));
      const side = (G.nm && G.nm[id]) || 'n';
      const nmx = side === 'e' ? rx + 4 : side === 'w' ? -rx - 4 : side === 'ne' ? rx * 0.7 + 1 : 0;
      const nmy = side === 'n' ? -ry - 5 : side === 's' ? ry + 13 : side === 'ne' ? -ry * 0.7 - 2 : 4;
      g.appendChild(sv('text', { x: nmx, y: nmy, class: 'vname',
        style: `font-family:Georgia,'Times New Roman',serif;font-style:italic;font-size:13px;font-weight:600;fill:var(--accent2);text-anchor:${side === 'e' || side === 'ne' ? 'start' : side === 'w' ? 'end' : 'middle'}` }, G.name ? G.name(id) : id));
      svg.appendChild(g);
    });
    labels.forEach((l) => svg.appendChild(l));
  }

  const FILL = { WHITE: '#fff', GRAY: '#bdc3c7', BLACK: '#34495e' };
  const legendHtml = (items) => items.map(([sw, t]) => `<span>${sw}${t}</span>`).join('');
  const dot = (fill, stroke) => `<i style="background:${fill};border-color:${stroke || '#888'};border-radius:50%"></i>`;
  const bar = (col, dash) => `<i style="background:transparent;border:0;border-top:3px ${dash ? 'dashed' : 'solid'} ${col};height:0;width:1em;vertical-align:3px"></i>`;

  /* ======================= BFS (CLRS 20.2) ======================= */
  // verbatim CLRS 4e p. 556
  const BFS_CODE = [
    'BFS(G, s)',
    '  for each vertex u ∈ G.V - {s}',
    '      u.color = WHITE',
    '      u.d = ∞',
    '      u.π = NIL',
    '  s.color = GRAY',
    '  s.d = 0',
    '  s.π = NIL',
    '  Q = ∅',
    '  ENQUEUE(Q, s)',
    '  while Q ≠ ∅',
    '      u = DEQUEUE(Q)',
    '      for each vertex v in G.Adj[u]  // search the neighbors of u',
    '          if v.color == WHITE  // is v being discovered now?',
    '              v.color = GRAY',
    '              v.d = u.d + 1',
    '              v.π = u',
    '              ENQUEUE(Q, v)  // v is now on the frontier',
    '      u.color = BLACK  // u is now behind the frontier',
  ];
  // Figure 20.3, positions after the figure (viewBox 300 x 225)
  const FIG203 = {
    key: 'fig203', label: 'Fig. 20.3', s: 's', directed: false, shape: 'circle', r: 12.5,
    V: ['r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z'],
    pos: { w: [108, 30], x: [212, 30], r: [60, 95], v: [157, 95], z: [260, 95], s: [108, 143], t: [36, 174], y: [181, 174], u: [108, 198] },
    nm: { w: 'n', x: 'n', r: 'n', v: 'n', z: 's', s: 'n', t: 's', y: 's', u: 's' },
    E: [['r', 's'], ['r', 't'], ['r', 'w'], ['s', 'u'], ['s', 'v'], ['t', 'u'], ['u', 'y'], ['v', 'w'], ['v', 'y'], ['w', 'x'], ['w', 'z'], ['x', 'y'], ['x', 'z']],
    parts: 'abcdefghij',
  };
  // Figure 20.2(a) (directed), source 3 as in Exercise 20.2-1; Adj lists of Figure 20.2(b)
  const FIG202 = {
    key: 'fig202', label: 'Fig. 20.2 (s = 3)', s: '3', directed: true, keepAdj: true, shape: 'circle', r: 12.5,
    V: ['1', '2', '3', '4', '5', '6'],
    pos: { 1: [50, 64], 2: [150, 64], 3: [250, 64], 4: [50, 167], 5: [150, 167], 6: [250, 167] },
    nm: { 1: 'n', 2: 'n', 3: 'n', 4: 's', 5: 's', 6: 's' },
    E: [['1', '2'], ['1', '4'], ['2', '5'], ['3', '6'], ['3', '5'], ['4', '2'], ['5', '4'], ['6', '6']],
    name: (id) => id,
  };
  function adjOf(G) {
    const adj = {};
    G.V.forEach((v) => (adj[v] = []));
    G.E.forEach(([u, v]) => { adj[u].push(v); if (!G.directed && u !== v) adj[v].push(u); });
    if (!G.keepAdj) G.V.forEach((v) => adj[v].sort());
    return adj;
  }

  function bfsFrames(G) {
    const adj = adjOf(G), s = G.s, F = [];
    const color = {}, d = {}, pi = {};
    G.V.forEach((v) => { color[v] = null; d[v] = null; pi[v] = null; });
    let Q = [], u = null, v = null, hot = null, part = 0, inited = false;
    const fig = G.key === 'fig203';
    const snap = (line, msg, o) => F.push(Object.assign({ G, color: Object.assign({}, color), d: Object.assign({}, d), pi: Object.assign({}, pi),
      Q: Q.slice(), u, v, hot, line, msg, inited }, o || {}));
    const dq = (q) => (q.length ? seq(q) : '∅');
    const nm = (x) => x;
    snap(0, `BFS(G, ${s}) on ${fig ? 'the undirected graph of Figure 20.3' : G.key === 'fig202' ? 'the directed graph of Figure 20.2(a), source 3 (Exercise 20.2-1)' : `a random connected graph, source s = ${s}`}.` +
      ` Adjacency lists ${G.key === 'fig202' ? 'as in Figure 20.2(b)' : 'in alphabetical order'}.`);
    G.V.forEach((x) => { if (x !== s) { color[x] = 'WHITE'; d[x] = Infinity; pi[x] = null; } });
    inited = true;
    snap([1, 2, 3, 4], `Lines 1–4: every vertex except ${s} is painted WHITE, with u.d = ∞ and u.π = NIL.`);
    color[s] = 'GRAY'; d[s] = 0; pi[s] = null;
    snap([5, 6, 7], `Lines 5–7: the source is discovered first: ${s}.color = GRAY, ${s}.d = 0, ${s}.π = NIL.`);
    Q = [s];
    snap([8, 9], `Lines 8–9: Q = ${dq(Q)}. Invariant: at the test in line 10, Q holds exactly the gray vertices.`);
    while (true) {
      u = null; v = null; hot = null;
      const tag = fig ? ` (Fig. 20.3(${G.parts[part]}))` : '';
      part++;
      if (!Q.length) break;
      snap(10, `Line 10: Q = ${dq(Q)} ≠ ∅, so the loop continues${tag}.`);
      u = Q.shift();
      snap(11, `u = DEQUEUE(Q) = ${u} (u.d = ${d[u]}). Now scan Adj[${u}] = ${adj[u].length ? seq(adj[u]) : '∅'}.`);
      for (const w of adj[u]) {
        v = w; hot = ekey(G, u, w);
        if (color[w] === 'WHITE') {
          snap([12, 13], `v = ${w}: ${w}.color == WHITE, so ${w} is being discovered now.`);
          color[w] = 'GRAY'; d[w] = d[u] + 1; pi[w] = u; Q.push(w);
          snap([14, 15, 16, 17], `${w}.color = GRAY, ${w}.d = ${u}.d + 1 = ${d[w]}, ${w}.π = ${u}; ENQUEUE gives Q = ${dq(Q)}. Tree edge (${u}, ${w}).`);
        } else {
          snap([12, 13], `v = ${w}: ${w} is ${color[w]}${w === u ? ' (a self-loop)' : ''}, already discovered (d = ${d[w]}); nothing to do.`);
        }
      }
      v = null; hot = null;
      color[u] = 'BLACK';
      snap(18, `Adj[${u}] fully scanned: ${u}.color = BLACK, ${u} is now behind the frontier. Q = ${dq(Q)}.`);
    }
    const reach = G.V.filter((x) => d[x] !== Infinity);
    const un = G.V.filter((x) => d[x] === Infinity);
    snap(10, `Q = ∅: done${fig ? ' (Fig. 20.3(j))' : ''}. ` + reach.map((x) => `${nm(x)}.d=${d[x]}`).join(' ') +
      (un.length ? `; ${un.join(', ')} unreachable: WHITE, d = ∞.` : '. Green edges: the breadth-first tree.'), { done: true });
    return wrapMsgs(F);
  }

  /* random connected undirected graph: 8 vertices on a 3 x 3 grid minus one cell, edges between
     grid neighbours (at most one diagonal per square, so no edge crosses a vertex) */
  function randomBfsGraph() {
    const cells = [];
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) cells.push([r, c]);
    cells.splice(Math.floor(Math.random() * 9), 1);
    const ids = 'abcdefgh'.split(''), pos = {}, nm = {}, at = {};
    cells.forEach(([r, c], i) => { const id = ids[i]; pos[id] = [55 + 95 * c, 32 + 83 * r]; nm[id] = r === 0 ? 'n' : r === 2 ? 's' : (c === 0 ? 'w' : c === 2 ? 'e' : 'ne'); at[r + ',' + c] = id; });
    const cand = [];
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      const p = at[r + ',' + c];
      if (!p) continue;
      if (at[r + ',' + (c + 1)]) cand.push([p, at[r + ',' + (c + 1)]]);
      if (at[(r + 1) + ',' + c]) cand.push([p, at[(r + 1) + ',' + c]]);
      if (Math.random() < 0.5) { if (at[(r + 1) + ',' + (c + 1)]) cand.push([p, at[(r + 1) + ',' + (c + 1)]]); }
      else if (at[r + ',' + (c + 1)] && at[(r + 1) + ',' + c]) cand.push([at[r + ',' + (c + 1)], at[(r + 1) + ',' + c]]);
    }
    const par = {};
    ids.forEach((x) => (par[x] = x));
    const find = (x) => (par[x] === x ? x : (par[x] = find(par[x])));
    const E = [];
    shuffle(cand).forEach(([p, q]) => {
      if (find(p) !== find(q)) { par[find(p)] = find(q); E.push([p, q]); }
      else if (Math.random() < 0.3) E.push([p, q]);
    });
    E.forEach((e) => e.sort());
    return { key: 'rand', label: 'random', s: ids[Math.floor(Math.random() * 8)], directed: false, shape: 'circle', r: 12.5, V: ids, pos, nm, E };
  }

  A.panels['d06-bfs'] = function (root) {
    root.style.minHeight = '428px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 444px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 20.3 (undirected, source s), Figure 20.2(a) (directed, source 3) or a random connected graph' });
    pick.append(A.el('option', { value: 'fig203' }, 'Fig. 20.3'), A.el('option', { value: 'fig202' }, 'Fig. 20.2(a), s = 3'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, rnd);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.25rem;background:transparent;border:0' });
    const qrow = A.el('div', { style: `height:2.6em;display:flex;align-items:flex-start;gap:3px;flex-wrap:nowrap;overflow:hidden;${MONO};font-size:.8em` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[dot('#fff', '#1a1a2e'), 'white'], [dot(FILL.GRAY), 'gray'], [dot(FILL.BLACK, FILL.BLACK), 'black'],
      [bar('#27ae60'), 'tree (π)'], [bar('var(--warn)', true), '(u, v)']]);
    left.append(inp, gbox, qrow, keyBox);
    const side = A.el('div', { class: 'side', style: 'font-size:.9em' });
    const codeBox = A.el('div');
    side.append(codeBox);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = f.G, S = { fill: {}, txt: {}, txtFill: {}, ring: {}, ecls: {}, hot: f.hot, data: {} };
        G.V.forEach((x) => {
          const c = f.color[x];
          S.fill[x] = c ? FILL[c] : '#fff';
          S.txt[x] = f.d[x] === null ? '' : f.d[x] === Infinity ? '∞' : f.d[x];
          if (c === 'BLACK') S.txtFill[x] = '#fff';
          if (f.pi[x] !== null) S.ecls[ekey(G, f.pi[x], x)] = 'tree';
          S.data[x] = { color: c || '', d: f.d[x] === Infinity ? 'inf' : f.d[x], pi: f.pi[x] };
        });
        if (f.u) S.ring[f.u] = 'var(--warn)';
        if (f.v && f.v !== f.u) S.ring[f.v] = 'var(--accent2)';
        const svg = sv('svg', { viewBox: '0 0 300 230', preserveAspectRatio: 'xMidYMid meet' });
        drawGraph(svg, G, S);
        gbox.replaceChildren(svg);
        code(codeBox, BFS_CODE, f.line);
        const cell = (x) => `<span style="display:inline-flex;flex-direction:column;align-items:center;min-width:1.7em">` +
          `<span style="border:1.5px solid #d4ac0d;background:#fdebd0;padding:0 .3em;font-style:italic;font-weight:700">${x}</span>` +
          `<span style="font-size:.85em;color:var(--muted)">${f.d[x]}</span></span>`;
        qrow.dataset.q = f.Q.join(',');
        qrow.innerHTML = `<b style="color:var(--accent2);margin-right:.3rem;font-style:italic">Q</b>` +
          (!f.inited || (f.line instanceof Array && f.line[0] < 8) || f.line === 0 ? '<span class="counter" style="margin:0">not created yet</span>'
            : f.Q.length ? f.Q.map(cell).join('') : '<span>∅</span>') +
          `<span class="counter" style="margin-left:auto;white-space:nowrap">ring: <b style="color:var(--warn)">u</b>, <b style="color:var(--accent2)">v</b></span>`;
      },
    });
    const run = (G) => st.load(bfsFrames(G));
    pick.onchange = () => run(pick.value === 'fig203' ? FIG203 : pick.value === 'fig202' ? FIG202 : randomBfsGraph());
    rnd.onclick = () => { pick.value = 'rand'; run(randomBfsGraph()); };
    root._load = (E, s) => { pick.value = 'rand'; const g = randomBfsGraph(); g.E = E; g.s = s; run(g); };   // for testing fixed edge sets
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG203);
  };

  /* ======================= DFS (CLRS 20.3) ======================= */
  // verbatim CLRS 4e p. 565
  const DFS_CODE = [
    'DFS(G)',
    '  for each vertex u ∈ G.V',
    '      u.color = WHITE',
    '      u.π = NIL',
    '  time = 0',
    '  for each vertex u ∈ G.V',
    '      if u.color == WHITE',
    '          DFS-VISIT(G, u)',
  ];
  const VISIT_CODE = [
    'DFS-VISIT(G, u)',
    '  time = time + 1  // white vertex u has just been discovered',
    '  u.d = time',
    '  u.color = GRAY',
    '  for each vertex v in G.Adj[u]  // explore each edge (u, v)',
    '      if v.color == WHITE',
    '          v.π = u',
    '          DFS-VISIT(G, v)',
    '  time = time + 1',
    '  u.f = time',
    '  u.color = BLACK  // blacken u; it is finished',
  ];
  // Figure 20.4 = Figure 20.2(a) with 1..6 renamed u..z; alphabetical order everywhere
  const FIG204 = {
    key: 'fig204', label: 'Fig. 20.4', directed: true, shape: 'ellipse', rx: 19, ry: 12,
    V: ['u', 'v', 'w', 'x', 'y', 'z'],
    pos: { u: [55, 34], v: [150, 34], w: [245, 34], x: [55, 114], y: [150, 114], z: [245, 114] },
    nm: { u: 'n', v: 'n', w: 'n', x: 's', y: 's', z: 's' },
    E: [['u', 'v'], ['u', 'x'], ['v', 'y'], ['w', 'y'], ['w', 'z'], ['x', 'v'], ['y', 'x'], ['z', 'z']],
    lab: { 'x>v': [-6, 6], 'w>y': [-6, 6] },
    order: ['u', 'v', 'w', 'x', 'y', 'z'],
    expect: { u: [1, 8], v: [2, 7], w: [9, 12], x: [4, 5], y: [3, 6], z: [10, 11] },
  };
  // Figure 20.5(a): the vertex and adjacency orders that give the figure's timestamps
  const FIG205 = {
    key: 'fig205', label: 'Fig. 20.5', directed: true, shape: 'ellipse', rx: 19, ry: 12, keepAdj: true,
    V: ['y', 'z', 's', 't', 'x', 'w', 'v', 'u'],
    pos: { y: [38, 34], z: [112, 34], s: [186, 34], t: [260, 34], x: [38, 114], w: [112, 114], v: [186, 114], u: [260, 114] },
    nm: { y: 'n', z: 'n', s: 'n', t: 'n', x: 's', w: 's', v: 's', u: 's' },
    E: [['s', 'z'], ['s', 'w'], ['z', 'y'], ['z', 'w'], ['y', 'x'], ['x', 'z'], ['w', 'x'], ['t', 'v'], ['t', 'u'], ['v', 's'], ['v', 'w'], ['u', 't'], ['u', 'v']],
    lab: { 'x>z': [-6, 6], 's>w': [-6, 6], 't>v': [6, -6] },
    order: ['s', 't', 'u', 'v', 'w', 'x', 'y', 'z'],
    expect: { s: [1, 10], z: [2, 9], y: [3, 6], x: [4, 5], w: [7, 8], t: [11, 16], v: [12, 13], u: [14, 15] },
  };

  /* random directed graph on a 2 x 4 grid (a b c d / e f g h); edges between grid neighbours,
     one diagonal per square, some antiparallel pairs; no self-loops */
  function randomGridDigraph(pEdge, pBoth) {
    const ids = 'abcdefgh'.split(''), pos = {}, nm = {};
    ids.forEach((id, i) => { const r = i < 4 ? 0 : 1, c = i % 4; pos[id] = [38 + 74 * c, 34 + 80 * r]; nm[id] = r ? 's' : 'n'; });
    const cand = [];
    for (let c = 0; c < 4; c++) {
      cand.push([ids[c], ids[c + 4], 0]);
      if (c < 3) {
        cand.push([ids[c], ids[c + 1], 0], [ids[c + 4], ids[c + 5], 0]);
        cand.push(Math.random() < 0.5 ? [ids[c], ids[c + 5], 1] : [ids[c + 1], ids[c + 4], 1]);
      }
    }
    const E = [];
    cand.forEach(([p, q, diag]) => {
      if (Math.random() > pEdge) return;
      if (!diag && Math.random() < pBoth) E.push([p, q], [q, p]);
      else E.push(Math.random() < 0.5 ? [p, q] : [q, p]);
    });
    return { ids, pos, nm, E };
  }
  function randomDfsGraph() {
    const r = randomGridDigraph(0.6, 0.12);
    return { key: 'rand', label: 'random', directed: true, shape: 'ellipse', rx: 19, ry: 12, V: r.ids, pos: r.pos, nm: r.nm, E: r.E, order: r.ids };
  }

  /* DFS frames. Returns frames plus the final d, f, π, edge classes. Used by d06-dfs and
     (phase 1 and phase 2) by d06-scc. */
  function dfsRun(G, adj, order, hooks) {
    const color = {}, d = {}, f = {}, pi = {}, ecls = {}, depth = {};
    G.V.forEach((v) => { color[v] = 'WHITE'; d[v] = null; f[v] = null; pi[v] = null; });
    let time = 0;
    const stack = [];
    const events = [];
    const visit = (u, root) => {
      time++; d[u] = time; color[u] = 'GRAY'; depth[u] = stack.length; stack.push(u);
      hooks.discover(u, { color, d, f, pi, ecls, time, stack, root });
      for (const v of adj[u]) {
        const k = u + '>' + v;
        const cv = color[v];
        const cls = cv === 'WHITE' ? 'T' : cv === 'GRAY' ? 'B' : d[u] < d[v] ? 'F' : 'C';
        ecls[k] = cls;
        hooks.explore(u, v, cls, cv, { color, d, f, pi, ecls, time, stack, root });
        if (cv === 'WHITE') {
          pi[v] = u;
          hooks.call(u, v, { color, d, f, pi, ecls, time, stack, root });
          visit(v, root);
          hooks.back(u, v, { color, d, f, pi, ecls, time, stack, root });
        }
      }
      time++; f[u] = time; color[u] = 'BLACK'; stack.pop();
      hooks.finish(u, { color, d, f, pi, ecls, time, stack, root });
    };
    hooks.init({ color, d, f, pi, ecls, time, stack });
    for (const u of order) {
      hooks.main(u, color[u], { color, d, f, pi, ecls, time, stack });
      if (color[u] === 'WHITE') { visit(u, u); hooks.tree(u, { color, d, f, pi, ecls, time, stack, root: u }); }
    }
    return { d, f, pi, ecls, depth, events };
  }
  const cp = (o) => Object.assign({}, o);

  function dfsFrames(G) {
    const adj = adjOf(G), F = [];
    const n = G.V.length;
    // first pass to get the depth of every vertex (rows of the parenthesis chart)
    const nop = () => {};
    const pre = dfsRun(G, adj, G.order, { init: nop, main: nop, discover: nop, explore: nop, call: nop, back: nop, finish: nop, tree: nop });
    const rows = Math.max(...Object.values(pre.depth)) + 1;
    let inited = false;
    const snap = (proc, line, msg, s, o) => F.push(Object.assign({ G, n, rows, depth: pre.depth, proc, line, msg, inited,
      color: cp(s.color), d: cp(s.d), f: cp(s.f), pi: cp(s.pi), ecls: cp(s.ecls), time: s.time, stack: s.stack.slice(), hot: null, cur: null, nb: null }, o || {}));
    const fig = G.key !== 'rand';
    const df = (s, x) => `${x}.d = ${s.d[x]}`;
    const CLS = { T: 'tree edge (T)', B: 'back edge (B)', F: 'forward edge (F)', C: 'cross edge (C)' };
    dfsRun(G, adj, G.order, {
      init: (s) => {
        snap('dfs', 0, `DFS(G) on ${G.key === 'fig204' ? 'the directed graph of Figure 20.4 (= Figure 20.2 with letters); vertices and adjacency lists in alphabetical order'
          : G.key === 'fig205' ? 'the graph of Figure 20.5(a). To match the figure the main loop starts at s, then t, and Adj[s] = ⟨z, w⟩, Adj[z] = ⟨y, w⟩, Adj[t] = ⟨v, u⟩'
            : 'a random directed graph; vertices and adjacency lists in alphabetical order'}.`, s);
        inited = true;
        snap('dfs', [1, 2, 3], 'Lines 1–3: every vertex is painted WHITE and gets π = NIL.', s);
        snap('dfs', 4, 'Line 4: time = 0. Each vertex will get u.d (discovery) and u.f (finish), integers from 1 to 2|V|.', s);
      },
      main: (u, c, s) => {
        if (c === 'WHITE') snap('dfs', [5, 6, 7], `Main loop, u = ${u}: ${u} is WHITE, so DFS-VISIT(G, ${u}) is called; ${u} becomes the root of a new depth-first tree.`, s, { cur: u });
        else snap('dfs', [5, 6], `Main loop, u = ${u}: ${u} is ${c} (already ${c === 'BLACK' ? 'finished' : 'discovered'}), so nothing to do.`, s, { cur: u });
      },
      discover: (u, s) => snap('visit', [1, 2, 3], `DFS-VISIT(G, ${u}): time = ${s.time}, ${df(s, u)}, ${u} turns GRAY. Call stack: ${s.stack.join(' → ')}.`, s, { cur: u }),
      explore: (u, v, cls, cv, s) => snap('visit', [4, 5], `Explore (${u}, ${v}): ${v} is ${cv}` +
        (cls === 'T' ? `, so (${u}, ${v}) is a ${CLS.T}.` : cls === 'B' ? `${u === v ? ' (self-loop)' : ` (an ancestor of ${u} on the stack)`}: ${CLS.B}.`
          : `, ${u}.d = ${s.d[u]} ${cls === 'F' ? '<' : '>'} ${v}.d = ${s.d[v]}: ${CLS[cls]}${cls === 'F' ? `; ${v} is a descendant of ${u}` : ''}.`), s,
      { cur: u, nb: v, hot: u + '>' + v }),
      call: (u, v, s) => snap('visit', [6, 7], `${v}.π = ${u}; recursive call DFS-VISIT(G, ${v}). ${u} stays GRAY on the stack.`, s, { cur: u, nb: v, hot: u + '>' + v }),
      back: nop,
      finish: (u, s) => snap('visit', [8, 9, 10], `Adj[${u}] done: time = ${s.time}, ${u}.f = ${s.time}, ${u} turns BLACK (interval [${s.d[u]}, ${s.f[u]}]).` +
        (s.stack.length ? ` Return to DFS-VISIT(G, ${s.stack[s.stack.length - 1]}).` : ' Return to DFS.'), s, { cur: u }),
      tree: nop,
    });
    const last = F[F.length - 1];
    const toks = [];
    for (let t = 1; t <= 2 * n; t++) G.V.forEach((x) => { if (last.d[x] === t) toks.push('(' + x); if (last.f[x] === t) toks.push(x + ')'); });
    F.push(Object.assign({}, last, { proc: 'dfs', line: [], cur: null, nb: null, hot: null, paren: true,
      msg: `Done. Parenthesis structure: ${toks.join(' ')}${fig ? ` (${G.key === 'fig204' ? 'Exercise 20.3-3' : 'Fig. 20.5(b)'}).` : '.'}` }));
    return wrapMsgs(F);
  }

  const ECLS_LEG = legendHtml([[bar('#27ae60'), 'T tree'], [bar('var(--purple)', true), 'B back'], [bar('var(--accent2)', true), 'F fwd'],
    [bar('var(--accent)', true), 'C cross'], [bar('var(--warn)', true), 'exploring']]);

  /* parenthesis chart below the graph: one bar [u.d, u.f] per vertex, row = depth in the forest */
  function parenChart(svg, f, top) {
    const n = f.n, T = 2 * n, X0 = 18, X1 = 286, ux = (X1 - X0) / (T - 1);
    const tx = (t) => X0 + (t - 1) * ux;
    const rowsH = 54, rh = Math.min(14, rowsH / f.rows);
    const numY = top + rowsH + 13, parY = numY + 15;
    for (let t = 1; t <= T; t++) {
      const on = t <= f.time;
      svg.appendChild(sv('line', { x1: tx(t), y1: top - 2, x2: tx(t), y2: top + rowsH, style: `stroke:${on ? '#f0d9b5' : '#efebe3'};stroke-width:1` }));
      svg.appendChild(sv('text', { x: tx(t), y: numY, style: `${MONO};font-size:9.5px;text-anchor:middle;fill:${t === f.time ? 'var(--accent)' : 'var(--muted)'};${t === f.time ? 'font-weight:700' : ''}` }, String(t)));
    }
    svg.appendChild(sv('text', { x: 2, y: numY, style: `${MONO};font-size:9px;fill:var(--muted)` }, 't'));
    f.G.V.forEach((x) => {
      if (f.d[x] === null) return;
      const y = top + f.depth[x] * rh, done = f.f[x] !== null;
      const x1 = tx(f.d[x]), x2 = done ? tx(f.f[x]) : Math.max(tx(f.time), x1 + 5);
      svg.appendChild(sv('rect', { x: x1, y: y + 0.5, width: x2 - x1, height: rh - 2, rx: 1.5, class: 'pbar', 'data-id': x,
        style: `fill:${done ? '#fdebd0' : '#fef9e7'};stroke:${done ? '#e59866' : 'var(--warn)'};stroke-width:1.2;${done ? '' : 'stroke-dasharray:3 2'}` }));
      if (x2 - x1 >= 8) svg.appendChild(sv('text', { x: (x1 + x2) / 2, y: y + rh / 2 + 3, style: `font-family:Georgia,serif;font-style:italic;font-size:${Math.min(11, rh)}px;font-weight:600;text-anchor:middle;fill:var(--ink)` }, x));
    });
    if (f.paren) {
      for (let t = 1; t <= T; t++) {
        const x = f.G.V.find((y) => f.d[y] === t || f.f[y] === t);
        const tok = f.d[x] === t ? '(' + x : x + ')';
        svg.appendChild(sv('text', { x: tx(t), y: parY, class: 'ptok', style: `font-family:Georgia,serif;font-style:italic;font-size:11px;text-anchor:middle;fill:var(--accent2);font-weight:600` }, tok));
      }
    } else {
      svg.appendChild(sv('text', { x: 150, y: parY, style: `${MONO};font-size:9.5px;text-anchor:middle;fill:var(--muted)` }, 'bar = [u.d, u.f]; nested bar = descendant'));
    }
  }

  A.panels['d06-dfs'] = function (root) {
    root.style.minHeight = '452px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 420px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 20.4, Figure 20.5(a) or a random directed graph' });
    pick.append(A.el('option', { value: 'fig204' }, 'Fig. 20.4'), A.el('option', { value: 'fig205' }, 'Fig. 20.5'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const timeBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.85em;color:var(--ink)` });
    inp.append(pick, rnd, timeBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;background:transparent;border:0' });
    const stackRow = A.el('div', { style: `height:1.7em;display:flex;align-items:center;gap:2px;white-space:nowrap;overflow:hidden;${MONO};font-size:.8em` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:0;gap:.3rem;font-size:.68em' });
    keyBox.innerHTML = ECLS_LEG;
    left.append(inp, gbox, stackRow, keyBox);
    const side = A.el('div', { class: 'side', style: 'font-size:.9em;gap:.4rem' });
    const c1 = A.el('div'), c2 = A.el('div');
    side.append(c1, c2);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = f.G, S = { fill: {}, txt: {}, txtFill: {}, ring: {}, ecls: {}, elab: {}, hot: f.hot, data: {} };
        G.V.forEach((x) => {
          const c = f.inited ? f.color[x] : null;
          S.fill[x] = c ? FILL[c] : '#fff';
          S.txt[x] = f.d[x] === null ? '' : `${f.d[x]}/${f.f[x] === null ? '' : f.f[x]}`;
          if (c === 'BLACK') S.txtFill[x] = '#fff';
          S.data[x] = { color: c || '', d: f.d[x], f: f.f[x], pi: f.pi[x] };
        });
        for (const k in f.ecls) { S.ecls[k] = f.ecls[k]; S.elab[k] = f.ecls[k]; }
        if (f.cur) S.ring[f.cur] = 'var(--warn)';
        if (f.nb && f.nb !== f.cur) S.ring[f.nb] = 'var(--accent2)';
        const svg = sv('svg', { viewBox: '0 0 300 252', preserveAspectRatio: 'xMidYMid meet' });
        drawGraph(svg, G, S);
        parenChart(svg, f, 156);
        gbox.replaceChildren(svg);
        code(c1, DFS_CODE, f.proc === 'dfs' ? f.line : []);
        code(c2, VISIT_CODE, f.proc === 'visit' ? f.line : []);
        timeBox.innerHTML = f.inited && !(f.line instanceof Array && f.line[0] === 1 && f.proc === 'dfs') ? `time = <b>${f.time}</b>` : 'time = –';
        stackRow.dataset.stack = f.stack.join(',');
        stackRow.innerHTML = `<b style="color:var(--accent2);margin-right:.3rem">stack</b><span class="pill" style="margin:0">DFS</span>` +
          (f.stack.length > 6 ? '<span style="color:var(--muted)">› …</span>' : '') +
          f.stack.map((x, i) => (i < f.stack.length - 6 ? '' : `<span style="color:var(--muted)">›</span>${pill(x, i === f.stack.length - 1 ? 'on' : '', 'margin:0;padding:.05rem .32rem;font-style:italic')}`)).join('') +
          (f.stack.length < 4 ? `<span class="counter" style="margin-left:auto">DFS-VISIT calls</span>` : '');
      },
    });
    const run = (G) => st.load(dfsFrames(G));
    pick.onchange = () => run(pick.value === 'fig204' ? FIG204 : pick.value === 'fig205' ? FIG205 : randomDfsGraph());
    rnd.onclick = () => { pick.value = 'rand'; run(randomDfsGraph()); };
    root._load = (E) => { pick.value = 'rand'; const g = randomDfsGraph(); g.E = E; run(g); };   // for testing fixed edge sets
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG204);
  };

  /* ======================= SCC (CLRS 20.5) ======================= */
  // verbatim CLRS 4e p. 577; lines 3 and 4 wrap with a hanging indent as in the book
  const SCC_CODE = [
    'STRONGLY-CONNECTED-COMPONENTS(G)',
    '  call DFS(G) to compute finish times u.f for each vertex u',
    '  create G^{T}',
    '  call DFS(G^{T}), but in the main loop of DFS, consider the vertices in order of decreasing u.f (as computed in line 1)',
    '  output the vertices of each tree in the depth-first forest formed in line 3 as a separate strongly connected component',
  ];
  const FIG209 = {
    key: 'fig209', label: 'Fig. 20.9', directed: true, shape: 'ellipse', rx: 21, ry: 12.5, keepAdj: true,
    V: ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'],
    pos: { a: [45, 40], b: [140, 40], c: [235, 40], d: [330, 40], e: [45, 140], f: [140, 140], g: [235, 140], h: [330, 140] },
    nm: { a: 'n', b: 'n', c: 'n', d: 'n', e: 's', f: 's', g: 's', h: 's' },
    // adjacency order: alphabetical except Adj[c] = <g, d>, which Figure 20.9(a)'s timestamps require
    E: [['a', 'b'], ['b', 'c'], ['b', 'e'], ['b', 'f'], ['c', 'g'], ['c', 'd'], ['d', 'c'], ['d', 'h'], ['e', 'a'], ['e', 'f'], ['f', 'g'], ['g', 'f'], ['g', 'h'], ['h', 'h']],
    order: ['c', 'b', 'a', 'd', 'e', 'f', 'g', 'h'],
    lab: {},
  };
  const COMP_FILL = ['#aed6f1', '#a9dfbf', '#f9e79f', '#f5b7b1', '#d2b4de', '#fad7a0', '#a3e4d7', '#d5dbdb'];
  function randomSccGraph() {
    const r = randomGridDigraph(0.75, 0.3);
    const pos = {};
    r.ids.forEach((id, i) => (pos[id] = [45 + 95 * (i % 4), i < 4 ? 40 : 140]));
    return { key: 'rand', label: 'random', directed: true, shape: 'ellipse', rx: 21, ry: 12.5, V: r.ids, pos, nm: r.nm, E: r.E, order: r.ids };
  }

  function sccFrames(G) {
    const adj = adjOf(G), F = [], nop = () => {};
    const GT = Object.assign({}, G, { E: G.E.map(([u, v]) => [v, u]), keepAdj: false, lab: {} });
    const adjT = adjOf(GT);
    const fig = G.key === 'fig209';
    let phase = 1, d1 = {}, f1 = {}, tree1 = {}, comp = {}, comps = [], tree2 = {}, order2 = [], ptr = null, done = [];
    const base = () => ({ G, GT, phase, d1: cp(d1), f1: cp(f1), tree1: cp(tree1), comp: cp(comp), comps: comps.map((c) => c.slice()), tree2: cp(tree2),
      order2: order2.slice(), ptr, done: done.slice() });
    const snap = (line, msg, o) => F.push(Object.assign(base(), { line, msg, hot: null, cur: null, gray: [] }, o || {}));
    snap(0, `SCC on ${fig ? 'Figure 20.9(a). To reproduce its timestamps, DFS(G) takes c first, then b (then a, d, e, f, g, h), and Adj[c] = ⟨g, d⟩'
      : 'a random directed graph (vertices and adjacency lists in alphabetical order)'}.`);
    // phase 1: DFS(G)
    const finished = [];
    dfsRun(G, adj, G.order, {
      init: nop, explore: nop, back: nop, tree: nop, call: nop,
      main: nop,
      discover: (u, s) => { d1 = cp(s.d); if (s.pi[u]) tree1[s.pi[u] + '>' + u] = 1;
        snap(1, `DFS(G): ${s.pi[u] ? `${u} discovered from ${s.pi[u]}` : `new tree rooted at ${u}`}, ${u}.d = ${s.d[u]}.`, { hot: s.pi[u] ? s.pi[u] + '>' + u : null, cur: u, gray: s.stack.slice() }); },
      finish: (u, s) => { f1 = cp(s.f); d1 = cp(s.d); finished.unshift(u); order2 = finished.slice();
        snap(1, `DFS(G): ${u} finishes, ${u}.f = ${s.f[u]}. By decreasing finish time: ${finished.map((x) => x + s.f[x]).join(' ')}.`, { cur: u, gray: s.stack.slice() }); },
    });
    phase = 2;
    snap(2, `Line 2: create G${'ᵀ'} by reversing every edge. G and G${'ᵀ'} have the same strongly connected components.`);
    phase = 3;
    // phase 2: DFS(G^T) in order of decreasing u.f
    let k = -1, cur = [];
    dfsRun(GT, adjT, order2, {
      init: nop, explore: nop, back: nop, call: nop,
      main: (u, c) => {
        k = order2.indexOf(u); ptr = u;
        if (c !== 'WHITE') snap(3, `Next in decreasing u.f: ${u} (f = ${f1[u]}) is already in component C${comp[u] + 1}; skip it.`, { cur: u });
      },
      discover: (u, s) => {
        if (!s.pi[u]) { cur = []; comps.push(cur); }
        comp[u] = comps.length - 1; cur.push(u);
        if (s.pi[u]) tree2[s.pi[u] + '>' + u] = 1;
        snap(3, s.pi[u] ? `DFS(G${'ᵀ'}): ${u} reached from ${s.pi[u]} along a reversed edge; ${u} joins this tree.`
          : `DFS(G${'ᵀ'}): ${u} (f = ${f1[u]}) is the white vertex with the largest u.f left: root of a new tree.`,
        { hot: s.pi[u] ? s.pi[u] + '>' + u : null, cur: u, root: s.root });
      },
      finish: nop,
      tree: (u) => {
        done.push(u);
        const c = comps[comps.length - 1].slice().sort();
        snap(4, `The tree rooted at ${u} is complete: output C${comps.length} = {${c.join(', ')}}` +
          `${comps.length === 1 ? '. No edge of Gᵀ leaves it to a white vertex.' : '. Edges of Gᵀ into earlier components are ignored (black).'}`, { cur: u, root: u });
      },
    });
    // G^SCC
    const cedges = {};
    G.E.forEach(([u, v]) => { if (comp[u] !== comp[v]) cedges[comp[u] + '>' + comp[v]] = 1; });
    phase = 4;
    const names = comps.map((c) => c.slice().sort().join(''));
    snap([], `Component graph G^SCC (Fig. 20.9(c)): one vertex per component, edge (Cᵢ, Cⱼ) if G has an edge from Cᵢ to Cⱼ. It is a DAG.`.replace('Fig. 20.9(c)', fig ? 'Fig. 20.9(c)' : 'contracted'),
      { cedges: Object.keys(cedges), names });
    snap([], `The components were found in the order ${names.join(', ')}: a topological order of G^SCC: an edge (C, C′) forces f(C) > f(C′) (Lemma 20.14).`,
      { cedges: Object.keys(cedges), names });
    F.forEach((x) => (x.msg = x.msg.replace(/G\^SCC/g, 'G<sup style="line-height:0">SCC</sup>')));
    return wrapMsgs(F);
  }

  function sccDraw(svg, f) {
    const G = f.G;
    if (f.phase === 4) {   // the component graph
      const pts = f.comps.map((c) => {
        const xs = c.map((v) => G.pos[v][0]), ys = c.map((v) => G.pos[v][1]);
        return [xs.reduce((p, q) => p + q, 0) / c.length, ys.reduce((p, q) => p + q, 0) / c.length];
      });
      pts.forEach((p, i) => {   // keep component vertices apart: fall back to the root's position
        for (let j = 0; j < i; j++) if (Math.hypot(p[0] - pts[j][0], p[1] - pts[j][1]) < 60) { pts[i] = G.pos[f.done[i]].slice(); break; }
      });
      const ids = f.comps.map((c, i) => 'C' + i), pos = {}, nm = {}, fill = {}, txt = {}, data = {};
      ids.forEach((id, i) => { pos[id] = pts[i]; nm[id] = 'n'; fill[id] = COMP_FILL[i % COMP_FILL.length]; txt[id] = f.names[i]; data[id] = { members: f.names[i] }; });
      const maxLen = Math.max(...f.names.map((s) => s.length));
      const H = { V: ids, pos, nm, E: f.cedges.map((k) => k.split('>').map((x) => 'C' + x)), directed: true, shape: 'ellipse', rx: Math.max(21, 4 + 3.4 * maxLen), ry: 13,
        name: (id) => 'C' + (Number(id.slice(1)) + 1) };
      drawGraph(svg, H, { fill, txt, data, ecls: {}, elab: {} });
      return;
    }
    const H = f.phase >= 2 ? f.GT : G;
    const S = { fill: {}, txt: {}, txtFill: {}, ring: {}, ecls: {}, hot: f.hot, data: {} };
    G.V.forEach((x) => {
      S.txt[x] = f.d1[x] === undefined || f.d1[x] === null ? '' : `${f.d1[x]}/${f.f1[x] === undefined || f.f1[x] === null ? '' : f.f1[x]}`;
      if (f.phase === 1) {
        const c = f.f1[x] != null ? 'BLACK' : f.d1[x] != null ? 'GRAY' : 'WHITE';
        S.fill[x] = FILL[c];
        if (c === 'BLACK') S.txtFill[x] = '#fff';
      } else {
        S.fill[x] = f.comp[x] !== undefined ? COMP_FILL[f.comp[x] % COMP_FILL.length] : '#fff';
        if (f.done.includes(x) || x === f.root) S.ring[x] = '#e67e22';
      }
      S.data[x] = { d: f.d1[x], f: f.f1[x], comp: f.comp[x] === undefined ? '' : f.comp[x] };
    });
    if (f.phase === 1) for (const k in f.tree1) S.ecls[k] = 'tree';
    if (f.phase === 3) for (const k in f.tree2) S.ecls[k] = 'tree';
    if (f.cur && f.phase === 1) S.ring[f.cur] = 'var(--warn)';
    drawGraph(svg, H, S);
  }

  A.panels['d06-scc'] = function (root) {
    root.style.minHeight = '447px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 380px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 20.9 or a random directed graph' });
    pick.append(A.el('option', { value: 'fig209' }, 'Fig. 20.9'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const which = A.el('span', { class: 'counter', style: `margin-left:auto;font-weight:700;color:var(--accent2);font-size:.85em` });
    inp.append(pick, rnd, which);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;background:transparent;border:0' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.45rem;height:1.4em' });
    left.append(inp, gbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.5rem' });
    const codeBox = A.el('div');
    const card = A.el('div', { class: 'card', style: 'height:10.1em;overflow:hidden' });
    side.append(codeBox, card);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const svg = sv('svg', { viewBox: '0 0 380 190', preserveAspectRatio: 'xMidYMid meet' });
        sccDraw(svg, f);
        gbox.replaceChildren(svg);
        code(codeBox, SCC_CODE, f.line);
        which.innerHTML = f.phase === 1 ? 'pass 1: G' : f.phase === 4 ? 'G<sup style="line-height:0">SCC</sup>' : f.phase === 2 ? 'G<sup style="line-height:0">T</sup> = G reversed' : 'pass 2: G<sup style="line-height:0">T</sup>';
        keyBox.innerHTML = f.phase === 1 ? legendHtml([[dot('#fff', '#1a1a2e'), 'white'], [dot(FILL.GRAY), 'gray'], [dot(FILL.BLACK, FILL.BLACK), 'black'], [bar('#27ae60'), 'tree edge'], [bar('var(--warn)', true), 'just used']])
          : f.phase === 4 ? legendHtml([[dot(COMP_FILL[0]), 'a component Cᵢ'], [bar('#95a5a6'), 'edge of G<sup style="line-height:0">SCC</sup>']])
            : legendHtml([[dot('#fff', '#e67e22'), 'tree root'], [dot(COMP_FILL[0]), 'component'], [bar('#27ae60'), 'tree edge'], [bar('var(--warn)', true), 'just used']]);
        const ord = f.order2.map((x) => pill(`${x}:${f.f1[x]}`, x === f.ptr && f.phase === 3 ? 'on' : f.comp[x] !== undefined ? 'ok' : '', 'margin:.05rem')).join('');
        const cl = f.comps.map((c, i) => `<span class="pill" data-comp="${c.slice().sort().join('')}" style="margin:.05rem;${f.comps.length > 4 ? 'font-size:.7em;padding:.05rem .35rem;' : ''}background:${COMP_FILL[i % COMP_FILL.length]}">C${i + 1}${f.comps.length > 4 ? ' ' : ' = '}{${c.slice().sort().join(f.comps.length > 4 ? ',' : ', ')}}</span>`).join('');
        card.dataset.order = f.order2.join(',');
        card.innerHTML = `<div class="title" style="margin-bottom:.1rem">Vertices by decreasing u.f</div><div style="min-height:2.6em">${ord || '<span class="counter" style="margin:0">filled in as vertices finish</span>'}</div>` +
          `<div class="title" style="margin:.2rem 0 .1rem">Strongly connected components</div><div>${cl || '<span class="counter" style="margin:0">found in line 3</span>'}</div>`;
      },
    });
    const run = (G) => st.load(sccFrames(G));
    pick.onchange = () => run(pick.value === 'fig209' ? FIG209 : randomSccGraph());
    rnd.onclick = () => { pick.value = 'rand'; run(randomSccGraph()); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG209);
  };
})();
