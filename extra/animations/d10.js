/* D10 Maximum flow (CLRS 4e Chapter 24):
   d10-ford-fulkerson: FORD-FULKERSON on the flow network of Figure 24.6, showing the
   network G with f/c on each edge and the residual network G_f with the augmenting
   path p and c_f(p); every edge of p updated by lines 5-8; at the end the minimum cut
   (S = vertices reachable from s in G_f) with c(S, T) = |f|.
   Presets: the augmenting paths of Figure 24.6(a)-(e); Edmonds-Karp (BFS shortest
   paths, neighbours scanned in the order s, v1, v2, v3, v4, t) on the same network;
   random 6-vertex networks with BFS.
   Figure 24.6 (read off the 4e figure PNG): s>v1 16, s>v2 13, v1>v3 12, v2>v1 4,
   v2>v4 14, v3>v2 9, v3>t 20, v4>v3 7, v4>t 4. Paths (a) s v1 v3 v2 v4 t (4),
   (b) s v2 v1 v3 t (4), (c) s v1 v2 v3 t (4, two reverse edges), (d) s v2 v4 v3 t (7),
   (e) s v1 v3 t (4); |f| = 23, S = {s, v1, v2, v4}, c(S, T) = 12 + 7 + 4.
   d10-matching: maximum bipartite matching (24.3) on Figure 24.8: the bipartite graph,
   its flow network G' (unit capacities), FORD-FULKERSON with BFS augmenting paths.
   Figure 24.8 (vertices unlabelled in the book; named l1..l5, r1..r4 top to bottom):
   l1r1 l2r1 l2r3 l3r2 l3r3 l3r4 l4r3 l5r3. From f = 0 BFS finds three direct paths;
   started from the matching of Figure 24.8(a), {(l1,r1), (l3,r3)}, BFS finds
   s l2 r3 l3 r2 t, which uses the reverse residual edge (r3, l3) and re-routes l3.
   Random bipartite graphs (4+4 or 5+5) are drawn until some BFS path re-routes. */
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
  const SUB = (t) => `<sub style="font-size:.75em;line-height:0">${t}</sub>`;
  const nm = (v) => (v.length > 1 ? v[0] + SUB(v.slice(1)) : v);   // v1 -> v<sub>1</sub>
  const pstr = (p) => p.map(nm).join(' → ');
  const ed = (u, v) => `(${nm(u)}, ${nm(v)})`;
  const setStr = (S) => `{${S.map(nm).join(', ')}}`;
  const BLUE = '#aed6f1', TAN = '#fdebd0';

  /* codeView with "_{..}" as a subscript (c_f, G_f) */
  function code(host, lines, active) {
    A.codeView(host, lines, active);
    host.querySelectorAll('.ln').forEach((ln) => {
      if (/_\{/.test(ln.innerHTML)) ln.innerHTML = ln.innerHTML.replace(/_\{([^}]*)\}/g, (m, t) => SUB(t));
    });
  }

  // verbatim CLRS 4e p. 686
  const FF_CODE = [
    'FORD-FULKERSON(G, s, t)',
    '  for each edge (u, v) ∈ G.E',
    '      (u, v).f = 0',
    '  while there exists a path p from s to t in the residual network G_{f}',
    '      c_{f}(p) = min {c_{f}(u, v) : (u, v) is in p}',
    '      for each edge (u, v) in p',
    '          if (u, v) ∈ G.E',
    '              (u, v).f = (u, v).f + c_{f}(p)',
    '          else (v, u).f = (v, u).f − c_{f}(p)',
    '  return f',
  ];

  /* ---------------- flow-network helpers ---------------- */
  // residual network (24.2): (u,v) ∈ E gives c_f(u,v) = c − f and c_f(v,u) = f (no antiparallel edges)
  function residual(G, f) {
    const R = [];
    G.E.forEach(([u, v, c]) => {
      const x = f[u + '>' + v];
      if (c - x > 0) R.push({ u, v, c: c - x, rev: false });
      if (x > 0) R.push({ u: v, v: u, c: x, rev: true });
    });
    return R;
  }
  // BFS in G_f; neighbours in the order of G.V. Returns {path, S}
  function bfsPath(G, f, s, t) {
    const R = residual(G, f), adj = {};
    G.V.forEach((x) => (adj[x] = []));
    R.forEach((e) => adj[e.u].push(e.v));
    const ord = (x) => G.V.indexOf(x);
    G.V.forEach((x) => adj[x].sort((a, b) => ord(a) - ord(b)));
    const pi = { [s]: null }, Q = [s];
    while (Q.length) {
      const u = Q.shift();
      for (const v of adj[u]) if (!(v in pi)) { pi[v] = u; Q.push(v); }
    }
    const S = G.V.filter((x) => x in pi);
    if (!(t in pi)) return { path: null, S };
    const p = [t];
    while (p[p.length - 1] !== s) p.push(pi[p[p.length - 1]]);
    return { path: p.reverse(), S };
  }
  const value = (G, f, s) => G.E.reduce((a, [u, v]) => a + (u === s ? f[u + '>' + v] : 0) - (v === s ? f[u + '>' + v] : 0), 0);

  /* ---------------- drawing ----------------
     edges: [{u, v, lab, kind}], bent automatically when (v, u) is also drawn */
  const EST = {
    base: { s: '#95a5a6', w: 1.5, t: 'var(--ink)' },
    flow: { s: '#2e86c1', w: 2.6, t: '#1f618d' },
    sat: { s: '#1f618d', w: 3.2, t: '#1f618d' },
    path: { s: 'var(--accent)', w: 3.4, t: 'var(--accent)' },
    bott: { s: 'var(--accent)', w: 4.6, t: 'var(--accent)' },
    cur: { s: 'var(--warn)', w: 4.2, t: '#b9770e' },
    done: { s: '#27ae60', w: 3.4, t: '#1e8449' },
    cut: { s: 'var(--accent)', w: 3.4, d: '6 3', t: 'var(--accent)' },
    rev: { s: 'var(--purple)', w: 3.4, d: '5 3', t: 'var(--purple)' },
    faint: { s: '#d5d8dc', w: 1.3, t: '#b3b6b7' },
  };
  function drawNet(svg, G, edges, S, idp) {
    const defs = sv('defs', {});
    Object.keys(EST).forEach((k) => {
      const m = sv('marker', { id: idp + k, viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: G.mk || 8, markerHeight: G.mk || 8,
        markerUnits: 'userSpaceOnUse', orient: 'auto-start-reverse' });
      m.appendChild(sv('path', { d: 'M0,0 L10,5 L0,10 z', style: `fill:${EST[k].s}` }));
      defs.appendChild(m);
    });
    svg.appendChild(defs);
    const R = G.r || 11, B = G.bend || 11;
    const has = new Set(edges.map((e) => e.u + '>' + e.v));
    const cx = G.cx, cy = G.cy;
    const unit = (p, q) => { const dx = q[0] - p[0], dy = q[1] - p[1], L = Math.hypot(dx, dy) || 1; return [dx / L, dy / L]; };
    const low = [], high = [], labels = [];
    edges.forEach((e) => {
      const k = e.u + '>' + e.v, kind = e.kind || 'base', st = EST[kind], a = G.pos[e.u], b = G.pos[e.v];
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy), nx = -dy / L, ny = dx / L;
      const bend = e.bend !== undefined ? e.bend : has.has(e.v + '>' + e.u) ? B : 0;
      const mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2, c = [mx + nx * bend, my + ny * bend];
      const ua = unit(a, bend ? c : b), ub = unit(b, bend ? c : a);
      const p1 = [a[0] + ua[0] * R, a[1] + ua[1] * R], p2 = [b[0] + ub[0] * (R + 1), b[1] + ub[1] * (R + 1)];
      const d = bend ? `M${p1[0]},${p1[1]} Q${c[0]},${c[1]} ${p2[0]},${p2[1]}` : `M${p1[0]},${p1[1]} L${p2[0]},${p2[1]}`;
      const p = sv('path', { d, class: 'g-edge', 'data-key': k, 'data-cls': kind, style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none` });
      if (!e.undirected) p.setAttribute('marker-end', `url(#${idp}${kind})`);
      (kind === 'base' || kind === 'faint' ? low : high).push(p);
      if (e.lab === undefined || e.lab === null || e.lab === '') return;
      let lx, ly;
      const lp = G.lp && G.lp[(e.bend || has.has(e.v + '>' + e.u) ? 'b:' : '') + k];
      if (lp) [lx, ly] = lp;
      else if (bend) { const o = bend / 2 + 7.5; lx = mx + nx * o; ly = my + ny * o; }
      else { let sx = nx, sy = ny; if (sx * (mx - cx) + sy * (my - cy) < 0) { sx = -sx; sy = -sy; } lx = mx + sx * 8; ly = my + sy * 8; }
      labels.push(sv('text', { x: lx, y: ly + 3.6, class: 'elab', 'data-key': k,
        style: `${MONO};font-size:10.5px;font-weight:700;text-anchor:middle;fill:${st.t};paint-order:stroke;stroke:#fafafa;stroke-width:3px` }, String(e.lab)));
    });
    low.concat(high).forEach((p) => svg.appendChild(p));
    G.V.forEach((id) => {
      if (S.hide && S.hide.includes(id)) return;
      const [x, y] = G.pos[id];
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': id });
      const ring = S.ring && S.ring[id];
      g.appendChild(sv('circle', { r: R, style: `fill:${(S.fill && S.fill[id]) || TAN};stroke:${ring || '#c0703a'};stroke-width:${ring ? 3 : 1.4}` }));
      const t = sv('text', { y: 4.2, style: `${SERIF};font-size:${G.fs || 13}px;font-weight:600;text-anchor:middle;fill:var(--ink)` });
      t.appendChild(sv('tspan', {}, id[0]));
      if (id.length > 1) t.appendChild(sv('tspan', { dy: 3, style: `font-size:${(G.fs || 13) * 0.68}px` }, id.slice(1)));
      g.appendChild(t);
      svg.appendChild(g);
    });
    labels.forEach((l) => svg.appendChild(l));
  }

  /* ======================= FORD-FULKERSON (CLRS 24.2) ======================= */
  const POS6 = { s: [20, 53], v1: [112, 19], v2: [112, 87], v3: [228, 19], v4: [228, 87], t: [320, 53] };
  const FIG246 = {
    key: 'fig', V: ['s', 'v1', 'v2', 'v3', 'v4', 't'], pos: POS6,
    E: [['s', 'v1', 16], ['s', 'v2', 13], ['v1', 'v3', 12], ['v2', 'v1', 4], ['v2', 'v4', 14], ['v3', 'v2', 9], ['v3', 't', 20], ['v4', 'v3', 7], ['v4', 't', 4]],
    paths: [['s', 'v1', 'v3', 'v2', 'v4', 't'], ['s', 'v2', 'v1', 'v3', 't'], ['s', 'v1', 'v2', 'v3', 't'], ['s', 'v2', 'v4', 'v3', 't'], ['s', 'v1', 'v3', 't']],
  };
  // random network on the positions of Figure 24.6: no antiparallel edges, t reachable from s
  function randomNet() {
    for (let tries = 0; tries < 200; tries++) {
      const E = [['s', 'v1', rr(4, 20)], ['s', 'v2', rr(4, 20)], ['v3', 't', rr(4, 20)], ['v4', 't', rr(4, 20)]];
      const flip = (a, b) => (Math.random() < 0.5 ? [a, b] : [b, a]);
      E.push([...flip('v1', 'v3'), rr(3, 16)], [...flip('v2', 'v4'), rr(3, 16)]);
      if (Math.random() < 0.8) E.push([...flip('v1', 'v2'), rr(2, 12)]);
      if (Math.random() < 0.8) E.push([...flip('v3', 'v4'), rr(2, 12)]);
      if (Math.random() < 0.85) E.push([...(Math.random() < 0.5 ? flip('v1', 'v4') : flip('v2', 'v3')), rr(2, 12)]);
      const G = { key: 'rand', V: FIG246.V, pos: POS6, E };
      // simulate Edmonds-Karp: keep networks with 2..5 augmentations
      const f = {};
      E.forEach(([u, v]) => (f[u + '>' + v] = 0));
      let n = 0;
      for (;;) {
        const { path } = bfsPath(G, f, 's', 't');
        if (!path) break;
        n++;
        const R = residual(G, f), es = path.slice(1).map((v, i) => R.find((e) => e.u === path[i] && e.v === v));
        const cf = Math.min(...es.map((e) => e.c));
        es.forEach((e) => { if (e.rev) f[e.v + '>' + e.u] -= cf; else f[e.u + '>' + e.v] += cf; });
      }
      if (n >= 2 && n <= 5) return G;
    }
    return Object.assign({}, FIG246, { key: 'rand' });
  }

  function ffFrames(G, mode) {
    const F = [], fig = mode === 'clrs';
    const cap = {};
    G.E.forEach(([u, v, c]) => (cap[u + '>' + v] = c));
    let f = null, k = 0, Rk = null, pk = null, cfk = null, bott = [], done = [];
    const snap = (o) => F.push(Object.assign({ G, mode, f: f && cp(f), R: f && residual(G, f), line: [], k, path: null, cf: null, bott: [], cur: null, done: [],
      val: f ? value(G, f, 's') : null, S: null, cut: null }, o));
    snap({ line: 0, msg: fig ? 'FORD-FULKERSON(G, s, t) on the flow network of Figure 24.6. The capacities c(u, v) label the edges; the augmenting paths will be those of Figure 24.6(a)–(e).'
      : mode === 'ek' ? 'Edmonds–Karp on Figure 24.6: line 3 finds p by breadth-first search in G' + SUB('f') + ' (a shortest path, fewest edges); neighbours are scanned in the order s, v' + SUB(1) + ', v' + SUB(2) + ', v' + SUB(3) + ', v' + SUB(4) + ', t.'
      : `FORD-FULKERSON with BFS (Edmonds–Karp) on a random network with ${G.E.length} edges (no antiparallel edges).` });
    f = {};
    G.E.forEach(([u, v]) => (f[u + '>' + v] = 0));
    snap({ line: [1, 2], msg: 'Lines 1–2: (u, v).f = 0 for every edge. With f = 0 the residual network G' + SUB('f') + ' is G itself: c' + SUB('f') + '(u, v) = c(u, v).' });
    for (;;) {
      const R = residual(G, f);
      let path = null, S = null;
      if (fig && k < G.paths.length) path = G.paths[k];
      else { const b = bfsPath(G, f, 's', 't'); path = b.path; S = b.S; }
      if (!path) {
        snap({ line: 3, S, msg: `Line 3: no path from s to t in G${SUB('f')}. From s, G${SUB('f')} reaches only S = ${setStr(S)} (green); |f| = ${value(G, f, 's')}.` });
        const cut = G.E.filter(([u, v]) => S.includes(u) && !S.includes(v)), back = G.E.filter(([u, v]) => !S.includes(u) && S.includes(v));
        const T = G.V.filter((x) => !S.includes(x)), cs = cut.reduce((a, e) => a + e[2], 0);
        snap({ line: 9, S, cut: cut.map(([u, v]) => u + '>' + v), fin: true,
          msg: `Line 9: return f. The cut (S, T), T = ${setStr(T)}: c(S, T) = ${cut.length <= 3 ? cut.map(([u, v]) => `c${ed(u, v)}`).join(' + ') + ' = ' : ''}${cut.map((e) => e[2]).join(' + ')} = ${cs} = |f| (max-flow min-cut).` +
            (back.length ? ` T → S edges carry f = 0.` : '') });
        break;
      }
      const es = path.slice(1).map((v, i) => R.find((e) => e.u === path[i] && e.v === v));
      if (es.some((e) => !e)) throw new Error('path not in G_f: ' + path.join(' '));
      k++;
      const cf = Math.min(...es.map((e) => e.c));
      const tag = fig ? ` (Fig. 24.6(${'abcde'[k - 1]}))` : '';
      const nrev = es.filter((e) => e.rev).length;
      snap({ line: 3, k, path, R, msg: `${k > 1 ? `|f| = ${value(G, f, 's')}. ` : ''}Line 3: augmenting path p = ${pstr(path)} in G${SUB('f')}${tag}` +
        (mode !== 'clrs' ? `, found by BFS: ${path.length - 1} edges, a shortest path` : '') + (nrev ? `. It uses ${nrev} reverse residual edge${nrev > 1 ? 's' : ''} (purple).` : '.') });
      bott = es.filter((e) => e.c === cf).map((e) => e.u + '>' + e.v);
      snap({ line: 4, k, path, cf, bott, R, msg: `Line 4: c${SUB('f')}(p) = min {${es.map((e) => e.c).join(', ')}} = ${cf}, the residual capacity of the bottleneck edge${bott.length > 1 ? 's' : ''} ${bott.map((b) => ed(...b.split('>'))).join(', ')}.` });
      done = [];
      es.forEach((e) => {
        let msg, line;
        if (!e.rev) {
          const key = e.u + '>' + e.v, old = f[key];
          f[key] += cf; line = [5, 6, 7];
          msg = `${ed(e.u, e.v)} ∈ G.E, so line 7 adds flow: ${ed(e.u, e.v)}.f = ${old} + ${cf} = ${f[key]} (capacity ${cap[key]}).`;
          snap({ line, k, path, cf, bott, R, cur: { r: e.u + '>' + e.v, g: key }, done: done.slice(), msg });
          done.push(key);
        } else {
          const key = e.v + '>' + e.u, old = f[key];
          f[key] -= cf; line = [5, 6, 8];
          msg = `${ed(e.u, e.v)} ∉ G.E: it is the reverse of ${ed(e.v, e.u)}, so line 8 cancels flow: ${ed(e.v, e.u)}.f = ${old} − ${cf} = ${f[key]}.`;
          snap({ line, k, path, cf, bott, R, cur: { r: e.u + '>' + e.v, g: key }, done: done.slice(), msg });
          done.push(key);
        }
      });
    }
    return wrapMsgs(F);
  }

  A.panels['d10-ford-fulkerson'] = function (root) {
    root.style.minHeight = '443px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 316px;gap:.7rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.35rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'the augmenting paths of Figure 24.6, Edmonds-Karp (BFS) on the same network, or a random network with BFS' });
    pick.append(A.el('option', { value: 'clrs' }, 'Fig. 24.6 paths'), A.el('option', { value: 'ek' }, 'Edmonds–Karp'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const vBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, vBox);
    const g1 = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;background:#fafafa' });
    const g2 = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;background:#fafafa' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[bar('#2e86c1'), 'f > 0'], [bar('var(--accent)'), 'path p'], [bar('var(--purple)', true), 'reverse edge'],
      [bar('var(--warn)'), 'updating'], [bar('#27ae60'), 'updated'], [dot('#a9dfbf', '#1e8449'), 'S']]);
    left.append(inp, g1, g2, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.4rem' });
    const codeBox = A.el('div');
    const card = A.el('div', { class: 'card', style: `padding:.3rem .5rem;${MONO};font-size:.76em;line-height:1.45` });
    side.append(codeBox, card);
    lay.append(left, side);
    root.appendChild(lay);
    const VB = '0 0 340 106';
    const caption = (svg, txt, sub) => {
      const t = sv('text', { x: 4, y: 12, class: 'cap', style: `${MONO};font-size:10px;font-weight:700;fill:var(--accent2)` });
      t.appendChild(sv('tspan', {}, txt));
      if (sub) { t.appendChild(sv('tspan', { dy: 2.5, style: 'font-size:7.5px' }, sub)); t.appendChild(sv('tspan', { dy: -2.5 }, ' ')); }
      svg.appendChild(t);
    };
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = Object.assign({ cx: 170, cy: 53, r: 11, bend: 10 }, f.G);
        const Sset = f.S || [];
        // the network G with f/c
        const fill = {};
        G.V.forEach((x) => (fill[x] = Sset.includes(x) ? '#a9dfbf' : TAN));
        const e1 = G.E.map(([u, v, c]) => {
          const key = u + '>' + v, x = f.f ? f.f[key] : null;
          let kind = x ? (x === c ? 'sat' : 'flow') : 'base';
          if (f.done.includes(key)) kind = 'done';
          if (f.cur && f.cur.g === key) kind = 'cur';
          if (f.cut && f.cut.includes(key)) kind = 'cut';
          return { u, v, lab: x === null ? String(c) : `${x}/${c}`, kind };
        });
        const s1 = sv('svg', { viewBox: VB, preserveAspectRatio: 'xMidYMid meet' });
        drawNet(s1, G, e1, { fill }, 'd10g-');
        caption(s1, f.f ? 'G: f/c' : 'G: c');
        if (f.cut) caption2(s1, 'cut (S, T)');
        g1.replaceChildren(s1);
        // the residual network G_f
        const s2 = sv('svg', { viewBox: VB, preserveAspectRatio: 'xMidYMid meet' });
        if (!f.R) {
          s2.appendChild(sv('text', { x: 170, y: 60, style: `${MONO};font-size:11px;text-anchor:middle;fill:var(--muted)` }, 'residual network: defined once f is set (lines 1–2)'));
        } else {
          const onP = new Set();
          if (f.path) f.path.slice(1).forEach((v, i) => onP.add(f.path[i] + '>' + v));
          const e2 = f.R.map((e) => {
            const key = e.u + '>' + e.v;
            let kind = e.rev ? 'faint' : 'base';
            if (e.rev) kind = 'base';
            if (onP.has(key)) kind = e.rev ? 'rev' : 'path';
            if (f.bott.includes(key) && f.cur === null) kind = 'bott';
            if (f.cur && f.cur.r === key) kind = 'cur';
            return { u: e.u, v: e.v, lab: e.c, kind };
          });
          drawNet(s2, G, e2, { fill }, 'd10r-');
        }
        caption(s2, 'G', 'f');
        g2.replaceChildren(s2);
        code(codeBox, FF_CODE, f.line);
        vBox.innerHTML = f.val === null ? '|f| = –' : `|f| = <b>${f.val}</b>`;
        let h = '';
        if (f.cut) {
          const T = G.V.filter((x) => !Sset.includes(x));
          h += `<div>S = ${setStr(Sset)}</div><div>T = ${setStr(T)}</div><div>c(S, T) = <b>${f.cut.reduce((a, k) => a + G.E.find((e) => e[0] + '>' + e[1] === k)[2], 0)}</b> = |f|</div>`;
        } else if (f.path) {
          h += `<div>augmentation <b>${f.k}</b>${f.mode === 'clrs' ? ` = Fig. 24.6(${'abcde'[f.k - 1]})` : ''}</div><div style="white-space:nowrap">p: ${pstr(f.path)}</div>` +
            `<div>c${SUB('f')}(p) = ${f.cf === null ? '?' : `<b style="color:var(--accent)">${f.cf}</b>`}</div>`;
        } else if (f.S) {
          h += `<div>no augmenting path</div><div>S = ${setStr(Sset)}</div><div>&nbsp;</div>`;
        } else {
          h += `<div>augmentations: 0</div><div>p: –</div><div>c${SUB('f')}(p): –</div>`;
        }
        card.innerHTML = h;
      },
    });
    function caption2(svg, txt) {
      svg.appendChild(sv('text', { x: 336, y: 12, class: 'cap', style: `${MONO};font-size:10px;font-weight:700;fill:var(--accent);text-anchor:end` }, txt));
    }
    const run = (k) => st.load(k === 'rand' ? ffFrames(randomNet(), 'rand') : ffFrames(FIG246, k));
    pick.onchange = () => run(pick.value);
    rnd.onclick = () => { pick.value = 'rand'; run('rand'); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run('clrs');
  };

  /* ======================= Maximum bipartite matching (CLRS 24.3) ======================= */
  const FIG248 = { key: 'fig', L: ['l1', 'l2', 'l3', 'l4', 'l5'], R: ['r1', 'r2', 'r3', 'r4'],
    E: [['l1', 'r1'], ['l2', 'r1'], ['l2', 'r3'], ['l3', 'r2'], ['l3', 'r3'], ['l3', 'r4'], ['l4', 'r3'], ['l5', 'r3']] };
  const FIG248A = Object.assign({}, FIG248, { key: 'figa', M0: [['l1', 'r1'], ['l3', 'r3']] });
  function netOf(B) {
    const V = ['s', ...B.L, ...B.R, 't'], pos = {}, mid = 90, sp = 33;
    pos.s = [18, mid]; pos.t = [334, mid];
    B.L.forEach((x, i) => (pos[x] = [125, mid + (i - (B.L.length - 1) / 2) * sp]));
    B.R.forEach((x, i) => (pos[x] = [228, mid + (i - (B.R.length - 1) / 2) * sp]));
    const E = B.L.map((x) => ['s', x, 1]).concat(B.E.map(([l, r]) => [l, r, 1]), B.R.map((x) => [x, 't', 1]));
    return { V, pos, E, B };
  }
  // simulate BFS augmentation from f; returns list of augmenting paths and whether a reverse edge is used
  function matchRun(B) {
    const G = netOf(B), f = {};
    G.E.forEach(([u, v]) => (f[u + '>' + v] = 0));
    (B.M0 || []).forEach(([l, r]) => { f['s>' + l] = f[l + '>' + r] = f[r + '>t'] = 1; });
    let rev = false, n = 0;
    for (;;) {
      const { path } = bfsPath(G, f, 's', 't');
      if (!path) break;
      n++;
      const R = residual(G, f);
      path.slice(1).forEach((v, i) => { const e = R.find((x) => x.u === path[i] && x.v === v); if (e.rev) { rev = true; f[v + '>' + path[i]] -= 1; } else f[path[i] + '>' + v] += 1; });
    }
    return { rev, n };
  }
  function randomBip() {
    for (let tries = 0; tries < 400; tries++) {
      const n = Math.random() < 0.5 ? 4 : 5;
      const L = Array.from({ length: n }, (_, i) => 'l' + (i + 1)), R = Array.from({ length: n }, (_, i) => 'r' + (i + 1));
      const E = [];
      L.forEach((l) => R.forEach((r) => { if (Math.random() < 0.38) E.push([l, r]); }));
      if (L.some((l) => !E.some((e) => e[0] === l)) || R.some((r) => !E.some((e) => e[1] === r))) continue;   // every vertex has an edge
      if (E.length > 2 * n + 1) continue;
      const B = { key: 'rand', L, R, E };
      const res = matchRun(B);
      if (res.rev || tries === 399) return Object.assign(B, { rev: res.rev });
    }
  }

  function matchFrames(B) {
    const F = [], G = netOf(B), fig = B.key !== 'rand';
    let f = null, k = 0, stage = 'bip', M = [];
    const matching = () => B.E.filter(([l, r]) => f && f[l + '>' + r] === 1);
    const snap = (o) => F.push(Object.assign({ G, B, stage, f: f && cp(f), line: [], k, path: null, revs: [], chg: [], S: null, val: f ? value(G, f, 's') : null,
      M: matching().map(([l, r]) => l + '-' + r) }, o));
    snap({ msg: fig ? `The bipartite graph of Figure 24.8: L = ${setStr(B.L)}, R = ${setStr(B.R)} (top to bottom), ${B.E.length} edges. Find a matching of maximum cardinality.`
      : `A random bipartite graph, |L| = |R| = ${B.L.length}, ${B.E.length} edges, every vertex with an edge${B.rev ? '; chosen so that some BFS path re-routes a match' : ''}.` });
    stage = 'net';
    snap({ line: 0, msg: `The flow network G′ (Figure 24.8(c)): new source s and sink t, edges (s, l) for l ∈ L, the edges of G directed L → R, edges (r, t) for r ∈ R; every capacity is 1.` });
    f = {};
    G.E.forEach(([u, v]) => (f[u + '>' + v] = 0));
    if (B.M0) {
      B.M0.forEach(([l, r]) => { f['s>' + l] = f[l + '>' + r] = f[r + '>t'] = 1; });
      snap({ line: [], msg: `Instead of f = 0 (lines 1–2), start from the flow of the matching in Figure 24.8(a), M = {${B.M0.map(([l, r]) => ed(l, r)).join(', ')}}: |f| = |M| = 2. Flow 1 is blue.` });
    } else snap({ line: [1, 2], msg: 'Lines 1–2: f = 0, the empty matching. Line 3 will use breadth-first search in G' + SUB('f') + ' (neighbours top to bottom).' });
    for (;;) {
      const { path, S } = bfsPath(G, f, 's', 't');
      const R = residual(G, f);
      if (!path) {
        snap({ line: 3, S, msg: `Line 3: no augmenting path; from s, G${SUB('f')} reaches only ${setStr(S)}. The flow is maximum.` });
        stage = 'bip';
        const Mf = matching();
        snap({ line: 9, fin: true, msg: `Line 9: return f. M = {(l, r) : f(l, r) = 1} = {${Mf.map(([l, r]) => ed(l, r)).join(', ')}} is maximum, |M| = |f| = ${Mf.length}` +
          (B.key !== 'rand' ? ' (Figure 24.8(b) shows another maximum matching of size 3).' : '.') });
        break;
      }
      k++;
      const es = path.slice(1).map((v, i) => R.find((e) => e.u === path[i] && e.v === v));
      const revs = es.filter((e) => e.rev).map((e) => e.u + '>' + e.v);
      snap({ line: 3, k, path, revs, msg: `Line 3: BFS finds p = ${pstr(path)} (${path.length - 1} edges)` +
        (revs.length > 2 ? `; its ${revs.length} purple reverse residual edges undo ${revs.length} matches.` : revs.length ? `; the purple reverse residual edge${revs.length > 1 ? 's' : ''} ${revs.map((x) => ed(...x.split('>'))).join(', ')} undo${revs.length > 1 ? '' : 'es'} ${revs.length > 1 ? 'those matches' : 'that match'}.` : ': a direct path through an unmatched l and an unmatched r.') });
      snap({ line: 4, k, path, revs, msg: `Line 4: c${SUB('f')}(p) = 1, since every residual capacity in G${SUB('f')} is 1.` });
      const chg = [];
      es.forEach((e) => { if (e.rev) { f[e.v + '>' + e.u] -= 1; chg.push(e.v + '>' + e.u); } else { f[e.u + '>' + e.v] += 1; chg.push(e.u + '>' + e.v); } });
      const newM = es.filter((e) => !e.rev && B.L.includes(e.u)).map((e) => ed(e.u, e.v)), gone = es.filter((e) => e.rev).map((e) => ed(e.v, e.u));
      snap({ line: revs.length ? [5, 6, 7, 8] : [5, 6, 7], k, path, revs, chg,
        msg: revs.length > 2 ? `Lines 5–8: +1 on the ${es.length - revs.length} forward edges of p, −1 on its ${revs.length} reverse edges (line 8): ${revs.length} pairs re-matched, one new. |M| = ${value(G, f, 's')}.`
          : `Lines 5–8: +1 on the ${es.length - revs.length} forward edges of p${revs.length ? `, −1 on ${gone.join(', ')} (line 8)` : ''}. Newly matched: ${newM.join(', ')}. |M| = ${value(G, f, 's')}.` });
    }
    return wrapMsgs(F);
  }

  A.panels['d10-matching'] = function (root) {
    root.style.minHeight = '407px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 356px;gap:.7rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.35rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'Figure 24.8 from f = 0, Figure 24.8 starting from the matching in (a) (a BFS path re-routes a match), or a random bipartite graph' });
    pick.append(A.el('option', { value: 'fig' }, 'Fig. 24.8, f = 0'), A.el('option', { value: 'figa' }, 'from 24.8(a)'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const vBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, vBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;background:#fafafa' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[bar('#2e86c1'), 'f = 1'], [bar('var(--accent)'), 'path p'], [bar('var(--purple)', true), 'reverse edge'],
      [bar('#27ae60'), 'changed'], [dot('#a9dfbf', '#1e8449'), 'reached']]);
    left.append(inp, gbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.4rem' });
    const codeBox = A.el('div');
    const card = A.el('div', { class: 'card', style: `padding:.3rem .5rem;${MONO};font-size:.76em;line-height:1.45;height:6.9em;overflow:hidden` });
    side.append(codeBox, card);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const G = Object.assign({ cx: 176, cy: 90, r: 10.5, fs: 12.5, mk: 7.5 }, f.G);
        const bip = f.stage === 'bip';
        const onP = new Set();
        if (f.path) f.path.slice(1).forEach((v, i) => onP.add(f.path[i] + '>' + v));
        const edges = [];
        G.E.forEach(([u, v]) => {
          const key = u + '>' + v, inner = u !== 's' && v !== 't';
          if (bip && !inner) return;
          const x = f.f ? f.f[key] : 0;
          let kind = x ? 'flow' : 'base';
          if (onP.has(key)) kind = 'path';
          if (f.chg.includes(key)) kind = x ? 'done' : 'faint';
          if (f.revs.includes(v + '>' + u)) kind = 'faint';   // drawn as the purple reverse edge below
          edges.push({ u, v, kind, undirected: bip });
        });
        f.revs.forEach((k) => { const [r, l] = k.split('>'); edges.push({ u: r, v: l, kind: 'rev', bend: -10 }); });
        const fill = {};
        G.V.forEach((x) => (fill[x] = f.S && f.S.includes(x) ? '#a9dfbf' : TAN));
        const svg = sv('svg', { viewBox: '0 0 352 184', preserveAspectRatio: 'xMidYMid meet' });
        drawNet(svg, G, edges, { fill, hide: bip ? ['s', 't'] : [] }, 'd10m-');
        [['L', 125], ['R', 228]].forEach(([t, x]) => svg.appendChild(sv('text', { x, y: 181, class: 'cap', style: `${SERIF};font-size:12px;font-weight:600;text-anchor:middle;fill:var(--accent2)` }, t)));
        if (!bip) svg.appendChild(sv('text', { x: 4, y: 12, class: 'cap', style: `${MONO};font-size:10px;font-weight:700;fill:var(--accent2)` }, 'G′: all c = 1'));
        gbox.replaceChildren(svg);
        code(codeBox, FF_CODE, f.line);
        vBox.innerHTML = f.val === null ? '|M| = –' : `|M| = |f| = <b>${f.val}</b>`;
        const Ms = f.M.map((x) => { const [l, r] = x.split('-'); return `(${nm(l)},${nm(r)})`; });
        card.innerHTML = `<div>${f.path ? `augmentation <b>${f.k}</b>${f.revs.length ? ' <span style="color:var(--purple)">(re-route)</span>' : ''}` : f.fin ? '<b>maximum matching</b>' : f.f ? 'flow f' : 'bipartite graph G'}</div>` +
          `<div style="white-space:nowrap">p: ${f.path ? f.path.map(nm).join('→') : '–'}</div>` + `<div>M = {${Ms.join(',')}}</div>`;
      },
    });
    const run = (k) => st.load(matchFrames(k === 'fig' ? FIG248 : k === 'figa' ? FIG248A : randomBip()));
    pick.onchange = () => run(pick.value);
    rnd.onclick = () => { pick.value = 'rand'; run('rand'); };
    root._load = (B) => { pick.value = 'rand'; st.load(matchFrames(Object.assign({ key: 'rand' }, B))); };   // for testing fixed graphs
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run('fig');
  };
})();
