/* D07 Disjoint sets and minimum spanning trees (CLRS 4e Chapters 19 and 21):
   d07-union-find: a disjoint-set forest with union by rank and path compression
   (19.3): MAKE-SET / UNION / LINK / FIND-SET on a CLRS-like sequence (UNION(e, g)
   as in Figure 19.4(b), a FIND-SET that compresses a 3-edge path as in Figure 19.5),
   a "pairs" sequence that reaches rank 3, a "chain" sequence (union by rank vs no
   heuristics) and random sequences;
   d07-kruskal: MST-KRUSKAL on the graph of Figure 21.1, edges in the order of
   Figure 21.4, and on random connected graphs with distinct weights;
   d07-prim: MST-PRIM from root a on Figure 21.1 (Figure 21.5) and on random graphs.
   Figure 21.1 (read off the 4e figure PNGs): ab4 ah8 bc8 bh11 cd7 cf4 ci2 de9 df14
   ef10 fg2 gh1 gi6 hi7. Figure 21.4 order: gh1 ci2 fg2 ab4 cf4 gi6 cd7 hi7 ah8 bc8
   de9 ef10 bh11 df14 = a stable sort of the alphabetical edge list by weight.
   Figure 21.5 order: a b c i f g h d e (the tie c/h at key 8 goes to c). */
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
  const wrapMsgs = (F) => { F.forEach((f) => (f.msg = `<span>${f.msg}</span>`)); return F; };
  const cp = (o) => Object.assign({}, o);
  const legendHtml = (items) => items.map(([sw, t]) => `<span>${sw}${t}</span>`).join('');
  const dot = (fill, stroke) => `<i style="background:${fill};border-color:${stroke || '#888'};border-radius:50%"></i>`;
  const bar = (col, dash) => `<i style="background:transparent;border:0;border-top:3px ${dash ? 'dashed' : 'solid'} ${col};height:0;width:1em;vertical-align:3px"></i>`;
  const COMP_FILL = ['#aed6f1', '#a9dfbf', '#f9e79f', '#f5b7b1', '#d2b4de', '#fad7a0', '#a3e4d7', '#d5dbdb'];
  const FIG = 'abcdefghijklmn';

  /* ======================= Disjoint-set forest (CLRS 19.3) ======================= */
  // verbatim CLRS 4e p. 530
  const MAKESET_CODE = ['MAKE-SET(x)', '  x.p = x', '  x.rank = 0'];
  const UNION_CODE = ['UNION(x, y)', '  LINK(FIND-SET(x), FIND-SET(y))'];
  const LINK_CODE = [
    'LINK(x, y)',
    '  if x.rank > y.rank',
    '      y.p = x',
    '  else x.p = y',
    '      if x.rank == y.rank',
    '          y.rank = y.rank + 1',
  ];
  const FIND_CODE = [
    'FIND-SET(x)',
    '  if x ≠ x.p  // not the root?',
    '      x.p = FIND-SET(x.p)  // the root becomes the parent',
    '  return x.p  // return the root',
  ];
  const U = (x, y) => ({ t: 'U', x, y }), Fd = (x) => ({ t: 'F', x });
  const UF_PRESETS = {
    fig: { key: 'fig', els: 'abcdefghij'.split(''),
      ops: [U('b', 'h'), U('e', 'c'), U('h', 'c'), U('g', 'd'), U('a', 'f'), U('d', 'f'), U('e', 'g'), U('i', 'a'), U('a', 'j'), Fd('b')],
      intro: 'Union by rank + path compression on a, …, j. UNION(e, g) links two rank-2 trees (cf. Fig. 19.4); the final FIND-SET(b) compresses a 3-edge path (cf. Fig. 19.5).' },
    pairs: { key: 'pairs', els: 'abcdefgh'.split(''),
      ops: [U('a', 'b'), U('c', 'd'), U('a', 'c'), U('e', 'f'), U('g', 'h'), U('e', 'g'), U('b', 'f'), Fd('a')],
      intro: 'Pairs, then pairs of pairs: each LINK of equal ranks raises the rank, so 8 elements reach rank 3 = lg 8. FIND-SET(a) then compresses the deepest find path.' },
    chain: { key: 'chain', els: 'abcdefgh'.split(''),
      ops: [U('a', 'b'), U('b', 'c'), U('c', 'd'), U('d', 'e'), U('e', 'f'), U('f', 'g'), U('g', 'h'), Fd('a')],
      intro: 'UNION(a, b), UNION(b, c), …: with no heuristics (always x.p = y) this builds a chain of height 7. Union by rank hangs each new node under the higher-rank root.' },
  };

  // a random sequence that contains at least one FIND-SET with a find path of 2+ edges
  function randomUF() {
    for (let t = 0; t < 60; t++) {
      const P = randomUF1();
      if (P.deepFind || t === 59) return P;
    }
  }
  function randomUF1() {
    const n = 8 + rint(3), els = FIG.slice(0, n).split('');
    let deepFind = false;
    const p = {}, rank = {};
    els.forEach((v) => { p[v] = v; rank[v] = 0; });
    const rootOf = (v) => { while (p[v] !== v) v = p[v]; return v; };
    const findc = (v) => { if (p[v] !== v) p[v] = findc(p[v]); return p[v]; };
    const depth = (v) => { let d = 0; while (p[v] !== v) { v = p[v]; d++; } return d; };
    const ops = [], MAX = 11;
    while (ops.length < MAX) {
      const nsets = new Set(els.map(rootOf)).size;
      const dmax = Math.max(...els.map(depth));
      const deep = els.filter((v) => depth(v) === dmax && dmax >= 2);
      const last = ops.length === MAX - 1;
      if (nsets === 1 && !deep.length) break;
      if (deep.length && (nsets === 1 || last || Math.random() < 0.28)) {
        const x = deep[rint(deep.length)];
        ops.push(Fd(x)); findc(x); deepFind = true;
      } else {
        const x = els[rint(n)], others = els.filter((v) => rootOf(v) !== rootOf(x));
        const y = others[rint(others.length)];
        ops.push(U(x, y));
        const rx = findc(x), ry = findc(y);
        if (rank[rx] > rank[ry]) p[ry] = rx; else { p[rx] = ry; if (rank[rx] === rank[ry]) rank[ry]++; }
      }
    }
    return { key: 'rand', els, ops, deepFind, intro: `Random sequence on ${els[0]}, …, ${els[n - 1]} (UNION only joins elements of different sets, as CLRS assumes).` };
  }

  function ufFrames(P) {
    const els = P.els, F = [], ops = [{ t: 'M' }].concat(P.ops);
    const p = {}, rank = {}, np = {};
    let k = -1, made = false;
    const depth = (par, v) => { let d = 0; while (par[v] !== v) { v = par[v]; d++; } return d; };
    const height = (par) => (made ? Math.max(0, ...els.map((v) => depth(par, v))) : 0);
    const snap = (hl, msg, o) => F.push(Object.assign({ P, els, ops, k, made, p: cp(p), rank: cp(rank), hl, msg,
      h: height(p), nh: height(np), path: [], hot: [], fresh: [], ghost: [], chg: [], ring: {} }, o || {}));
    const nfind = (v) => { while (np[v] !== v) v = np[v]; return v; };
    const find = (x, base) => {
      const path = [x];
      while (p[path[path.length - 1]] !== path[path.length - 1]) path.push(p[path[path.length - 1]]);
      const r = path[path.length - 1], call = `FIND-SET(${x})`;
      if (path.length === 1) {
        snap(Object.assign({ find: [1, 3] }, base), `${call}: ${x} = ${x}.p, so ${x} is a root: line 1 fails and line 3 returns ${x}.`, { path, ring: { [x]: 'x' } });
        return r;
      }
      if (path.length === 2) {
        snap(Object.assign({ find: [1, 2, 3] }, base), `${call}: ${x} ≠ ${x}.p, so line 2 calls FIND-SET(${r}), which returns the root ${r}; ${x}.p = ${r} is unchanged. Returns ${r}.`, { path, hot: [x] });
        return r;
      }
      snap(Object.assign({ find: [1, 2] }, base), `${call}: ${x} ≠ ${x}.p, so line 2 recurses up the find path ${path.join(' → ')}. At the root ${r} line 1 fails and line 3 returns ${r}.`, { path, hot: path.slice(0, -1) });
      const moved = path.slice(0, -2), ghost = moved.map((v) => [v, p[v]]);
      moved.forEach((v) => (p[v] = r));
      snap(Object.assign({ find: [2, 3] }, base), `Path compression: as the recursion unwinds, line 2 points each node on the path at the root: ${ghost.map(([v, o]) => `${v}.p: ${o} → ${r}`).join(', ')}. Ranks unchanged.${base.union ? ' (FIND-SET inside UNION compresses too.)' : ''} Returns ${r}.`,
        { path, ghost, fresh: moved, chg: moved.map((v) => v + ':p') });
      return r;
    };
    const link = (x, y, base, naive) => {
      const ring = { [x]: 'x', [y]: 'y' };
      snap(Object.assign({ link: 1 }, base), `LINK(${x}, ${y}) on the two roots: ${x}.rank = ${rank[x]}, ${y}.rank = ${rank[y]}. Line 1: is ${x}.rank > ${y}.rank?`, { ring });
      naive();
      if (rank[x] > rank[y]) {
        p[y] = x;
        snap(Object.assign({ link: [1, 2] }, base), `Yes: line 2 sets ${y}.p = ${x}; the root of higher rank becomes the parent. No rank changes.`, { ring, fresh: [y], chg: [y + ':p'] });
      } else if (rank[x] === rank[y]) {
        p[x] = y; rank[y]++;
        snap(Object.assign({ link: [3, 4, 5] }, base), `No, the ranks are equal: line 3 sets ${x}.p = ${y}, and line 5 increments ${y}.rank to ${rank[y]}.`, { ring, fresh: [x], chg: [x + ':p', y + ':rank'] });
      } else {
        p[x] = y;
        snap(Object.assign({ link: [3, 4] }, base), `No, ${x}.rank < ${y}.rank: line 3 sets ${x}.p = ${y}. The ranks differ, so line 5 is skipped and no rank changes.`, { ring, fresh: [x], chg: [x + ':p'] });
      }
    };
    snap({}, P.intro);
    k = 0; made = true;
    els.forEach((v) => { p[v] = v; rank[v] = 0; np[v] = v; });
    snap({ make: [1, 2] }, `MAKE-SET(x) for x = ${els[0]}, …, ${els[els.length - 1]}: ${els.length} one-node trees. Each node is its own parent (the self-loop marks a root) and has rank 0.`,
      { chg: els.map((v) => v + ':p').concat(els.map((v) => v + ':rank')) });
    for (k = 1; k < ops.length; k++) {
      const op = ops[k];
      if (op.t === 'U') {
        const base = { union: 1 };
        snap(base, `UNION(${op.x}, ${op.y}) = LINK(FIND-SET(${op.x}), FIND-SET(${op.y})): first find the two roots.`, { ring: { [op.x]: 'x', [op.y]: 'y' } });
        const rx = find(op.x, base), ry = find(op.y, base);
        link(rx, ry, base, () => { np[nfind(op.x)] = nfind(op.y); });
      } else {
        find(op.x, {});
      }
    }
    k = ops.length;
    const groups = {};
    els.forEach((v) => { let r = v; while (p[r] !== r) r = p[r]; (groups[r] = groups[r] || []).push(v); });
    const rs = Object.keys(groups).sort(), gs = rs.map((r) => `{${groups[r].join(',')}}`);
    snap({}, `Done: ${gs.join(' ')}, representative${rs.length > 1 ? 's' : ''} ${rs.join(', ')}. Height ${height(p)} with both heuristics; the same operations without them give height ${height(np)}.`, { done: true });
    return wrapMsgs(F);
  }

  /* forest layout: trees left to right by root name, children alphabetical; x from leaf slots */
  function forestLayout(els, p, W, H) {
    const ch = {}, roots = [];
    els.forEach((v) => (ch[v] = []));
    els.forEach((v) => (p[v] === v ? roots.push(v) : ch[p[v]].push(v)));
    const leaves = (v) => (ch[v].length ? ch[v].reduce((s, c) => s + leaves(c), 0) : 1);
    const tot = roots.reduce((s, r) => s + leaves(r), 0);
    const slot = Math.min(42, (W - 24) / tot);
    let x = (W - slot * tot) / 2;
    const pos = {}, Y0 = 30, LH = 32;
    const place = (v, d) => {
      if (!ch[v].length) { pos[v] = [x + slot / 2, Y0 + d * LH]; x += slot; return; }
      ch[v].forEach((c) => place(c, d + 1));
      pos[v] = [(pos[ch[v][0]][0] + pos[ch[v][ch[v].length - 1]][0]) / 2, Y0 + d * LH];
    };
    roots.forEach((r) => place(r, 0));
    return pos;
  }
  const UST = { ptr: { s: '#7f8c8d', w: 1.6 }, hot: { s: 'var(--warn)', w: 3, d: '6 3' }, fresh: { s: '#27ae60', w: 3 } };

  function drawForest(svg, f, W, H) {
    if (!f.made) {
      svg.appendChild(sv('text', { x: W / 2, y: H / 2, style: `${MONO};font-size:11px;text-anchor:middle;fill:var(--muted)` }, 'no sets yet: MAKE-SET creates one tree per element'));
      return;
    }
    const R = 13.5, pos = forestLayout(f.els, f.p, W, H);
    const defs = sv('defs', {});
    Object.keys(UST).forEach((k) => {
      const m = sv('marker', { id: 'd07u-' + k, viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '8', markerHeight: '8',
        markerUnits: 'userSpaceOnUse', orient: 'auto-start-reverse' });
      m.appendChild(sv('path', { d: 'M0,0 L10,5 L0,10 z', style: `fill:${UST[k].s}` }));
      defs.appendChild(m);
    });
    svg.appendChild(defs);
    const seg = (a, b, ea, eb) => {
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy) || 1;
      return [a[0] + dx / L * ea, a[1] + dy / L * ea, b[0] - dx / L * eb, b[1] - dy / L * eb];
    };
    f.ghost.forEach(([v, o]) => {   // the pointer before compression
      const [x1, y1, x2, y2] = seg(pos[v], pos[o], R, R);
      svg.appendChild(sv('path', { d: `M${x1},${y1} L${x2},${y2}`, class: 'ghost', 'data-key': `${v}>${o}`, style: 'stroke:#e6b0aa;stroke-width:1.6;stroke-dasharray:3 3;fill:none' }));
    });
    f.els.forEach((v) => {
      const q = f.p[v];
      if (q === v) return;
      const kind = f.fresh.includes(v) ? 'fresh' : f.hot.includes(v) ? 'hot' : 'ptr', st = UST[kind];
      const [x1, y1, x2, y2] = seg(pos[v], pos[q], R, R + 1.5);
      svg.appendChild(sv('path', { d: `M${x1},${y1} L${x2},${y2}`, class: 'g-edge', 'data-key': `${v}>${q}`, 'data-cls': kind, 'marker-end': `url(#d07u-${kind})`,
        style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none` }));
    });
    const onPath = new Set(f.path);
    f.els.forEach((v) => {
      const [x, y] = pos[v], root = f.p[v] === v;
      if (root) svg.appendChild(sv('path', { d: `M${x - 6},${y - R + 1} C${x - 15},${y - R - 17} ${x + 15},${y - R - 17} ${x + 6.5},${y - R + 1.5}`, class: 'loop',
        'marker-end': 'url(#d07u-ptr)', style: 'stroke:#7f8c8d;stroke-width:1.4;fill:none' }));
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': v, 'data-p': f.p[v], 'data-rank': f.rank[v] });
      const ring = f.ring[v] === 'x' ? 'var(--warn)' : f.ring[v] === 'y' ? 'var(--accent2)' : onPath ? (onPath.has(v) ? 'var(--warn)' : null) : null;
      g.appendChild(sv('circle', { r: R, style: `fill:${root ? '#f9e79f' : '#fff'};stroke:${ring || 'var(--ink)'};stroke-width:${ring ? 3 : 1.6}` }));
      g.appendChild(sv('text', { y: -0.5, style: `${SERIF};font-size:13px;font-weight:600;text-anchor:middle;fill:var(--ink)` }, v));
      g.appendChild(sv('text', { y: 11.2, class: 'rank', style: `${MONO};font-size:8px;font-weight:700;text-anchor:middle;fill:var(--accent)` }, String(f.rank[v])));
      svg.appendChild(g);
    });
  }

  A.panels['d07-union-find'] = function (root) {
    root.style.minHeight = '457px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 330px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'a sequence in the spirit of Figures 19.4 and 19.5, pairs reaching rank 3, a chain sequence, or a random sequence' });
    pick.append(A.el('option', { value: 'fig' }, 'Fig. 19.4/19.5'), A.el('option', { value: 'pairs' }, 'pairs → rank 3'),
      A.el('option', { value: 'chain' }, 'chain'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const hBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.72em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, hBox);
    const opRow = A.el('div', { style: `height:3.05em;margin-top:.2rem;display:flex;flex-wrap:wrap;align-content:flex-start;gap:0 1px;overflow:hidden;${MONO};font-size:.85em` });
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.1rem;background:transparent;border:0' });
    const tbox = A.el("div", { style: "font-size:.8em;margin-top:-.1rem" });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.4rem;white-space:nowrap' });
    keyBox.innerHTML = legendHtml([[dot('#f9e79f', '#1a1a2e'), 'root'], ['<b style="color:var(--accent);margin-right:.2em">2</b>', 'rank'],
      [bar('#7f8c8d'), 'x.p'], [bar('var(--warn)', true), 'path'], [bar('#27ae60'), 'new'], [bar('#e6b0aa', true), 'old'], ['', 'U/F: UNION/FIND-SET']]);
    left.append(inp, opRow, gbox, tbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'font-size:.9em;gap:.35rem' });
    const cM = A.el('div'), cU = A.el('div'), cL = A.el('div'), cF = A.el('div');
    side.append(cM, cU, cL, cF);
    lay.append(left, side);
    root.appendChild(lay);
    const W = 360, H = 141;
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const svg = sv('svg', { viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'xMidYMid meet' });
        drawForest(svg, f, W, H);
        gbox.replaceChildren(svg);
        A.codeView(cM, MAKESET_CODE, f.hl.make || []);
        A.codeView(cU, UNION_CODE, f.hl.union || []);
        A.codeView(cL, LINK_CODE, f.hl.link || []);
        A.codeView(cF, FIND_CODE, f.hl.find || []);
        opRow.dataset.k = f.k;
        opRow.innerHTML = '<span class="counter" style="margin:.12rem .25rem 0 0" title="U = UNION, F = FIND-SET">ops</span>' + f.ops.map((o, i) => {
          const lab = o.t === 'M' ? `MAKE-SET ${f.els[0]}–${f.els[f.els.length - 1]}` : o.t === 'U' ? `U(${o.x},${o.y})` : `F(${o.x})`;
          return pill(lab, i === f.k ? 'on' : i < f.k ? 'ok' : '', 'margin:.08rem 0;padding:.02rem .3rem;font-size:.72em', ` data-op="${i}"`);
        }).join('');
        const cls = {};
        f.chg.forEach((c) => { const [v, a] = c.split(':'); cls[(a === 'p' ? 0 : 1) + ',' + f.els.indexOf(v)] = 'cur'; });
        f.path.forEach((v) => { const j = f.els.indexOf(v); if (!cls['0,' + j]) cls['0,' + j] = 'dep'; });
        A.tableView(tbox, { corner: 'x', cols: f.els, cls,
          rows: [{ head: 'x.p', cells: f.els.map((v) => (f.made ? f.p[v] : null)) }, { head: 'x.rank', cells: f.els.map((v) => (f.made ? f.rank[v] : null)) }] });
        hBox.innerHTML = f.made ? `height <b>${f.h}</b> (none: ${f.nh})` : 'height –';
      },
    });
    const run = (P) => st.load(ufFrames(P));
    pick.onchange = () => run(pick.value === 'rand' ? randomUF() : UF_PRESETS[pick.value]);
    rnd.onclick = () => { pick.value = 'rand'; run(randomUF()); };
    root._load = (els, ops) => { pick.value = 'rand'; run({ key: 'rand', els, ops, intro: 'test sequence' }); };   // for testing fixed sequences
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(UF_PRESETS.fig);
  };

  /* ======================= weighted undirected graphs (Chapter 21) ======================= */
  // Figure 21.1, coordinates measured on the figure PNG
  const FIG211 = {
    key: 'fig211', V: 'abcdefghi'.split(''),
    pos: { a: [110, 167], b: [232, 45], c: [473, 45], d: [714, 45], e: [836, 167], f: [714, 287], g: [473, 287], h: [232, 287], i: [352, 167] },
    side: { a: 'w', b: 'n', c: 'n', d: 'n', e: 'e', f: 's', g: 's', h: 's', i: 'n' },
    E: [['a', 'b', 4], ['a', 'h', 8], ['b', 'c', 8], ['b', 'h', 11], ['c', 'd', 7], ['c', 'f', 4], ['c', 'i', 2], ['d', 'e', 9],
      ['d', 'f', 14], ['e', 'f', 10], ['f', 'g', 2], ['g', 'h', 1], ['g', 'i', 6], ['h', 'i', 7]],
    lab: { 'c-f': [-1, 3] },
  };
  const ekey = (u, v) => (u < v ? `${u}-${v}` : `${v}-${u}`);
  // random connected graph on a 2 x 4 grid (sometimes minus a corner): grid edges plus one
  // diagonal per square, distinct weights 1..20, at most 13 edges
  function randomWG() {
    let cells = [];
    for (let r = 0; r < 2; r++) for (let c = 0; c < 4; c++) cells.push([r, c]);
    if (Math.random() < 0.5) { const drop = [0, 3, 4, 7][rint(4)]; cells = cells.filter((_, i) => i !== drop); }
    const at = {}, pos = {}, side = {}, V = [];
    cells.forEach(([r, c], i) => { const id = FIG[i]; V.push(id); at[r + ',' + c] = id; pos[id] = [110 + 242 * c, 45 + 242 * r]; side[id] = r ? 's' : 'n'; });
    const cand = [];
    for (let c = 0; c < 4; c++) {
      const t = at['0,' + c], b = at['1,' + c];
      if (t && b) cand.push([t, b]);
      if (c < 3) {
        const t2 = at['0,' + (c + 1)], b2 = at['1,' + (c + 1)];
        if (t && t2) cand.push([t, t2]);
        if (b && b2) cand.push([b, b2]);
        if (Math.random() < 0.5) { if (t && b2) cand.push([t, b2]); } else if (t2 && b) cand.push([t2, b]);
      }
    }
    const par = {};
    V.forEach((x) => (par[x] = x));
    const find = (x) => (par[x] === x ? x : (par[x] = find(par[x])));
    const E = [];
    shuffle(cand).forEach(([p, q]) => {
      if (find(p) !== find(q)) { par[find(p)] = find(q); E.push([p, q]); } else if (Math.random() < 0.6) E.push([p, q]);
    });
    const ws = shuffle(Array.from({ length: 20 }, (_, i) => i + 1));
    const EE = E.map(([p, q], i) => (p < q ? [p, q, ws[i]] : [q, p, ws[i]]));
    EE.sort((x, y) => (x[0] + x[1] < y[0] + y[1] ? -1 : 1));
    return { key: 'rand', V, pos, side, E: EE, lab: {} };
  }
  function scaleG(G, s, ox, oy) {
    const pos = {};
    for (const v in G.pos) pos[v] = [ox + (G.pos[v][0] - 110) * s, oy + (G.pos[v][1] - 45) * s];
    return Object.assign({}, G, { pos });
  }
  const WST = {
    base: { s: '#95a5a6', w: 1.7 },
    A: { s: '#2e86c1', w: 4.5 },
    add: { s: '#e67e22', w: 5 },
    rej: { s: '#d5d8dc', w: 1.6, d: '4 3' },
    hot: { s: 'var(--warn)', w: 3.5, d: '6 4' },
    cand: { s: '#85c1e9', w: 2.6, d: '5 3' },
  };
  function drawWG(svg, G, S) {
    const R = G.r || 11;
    const cx = G.V.reduce((s, v) => s + G.pos[v][0], 0) / G.V.length, cy = G.V.reduce((s, v) => s + G.pos[v][1], 0) / G.V.length;
    const labels = [];
    G.E.forEach(([u, v, w]) => {
      const k = ekey(u, v);
      let kind = (S.ecls && S.ecls[k]) || 'base';
      if (S.hot === k) kind = 'hot';
      const st = WST[kind], a = G.pos[u], b = G.pos[v];
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy);
      const x1 = a[0] + dx / L * R, y1 = a[1] + dy / L * R, x2 = b[0] - dx / L * R, y2 = b[1] - dy / L * R;
      svg.appendChild(sv('path', { d: `M${x1},${y1} L${x2},${y2}`, class: 'g-edge', 'data-key': k, 'data-cls': kind,
        style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none;stroke-linecap:round` }));
      const mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2;
      let nx = -dy / L, ny = dx / L;
      if (nx * (mx - cx) + ny * (my - cy) < 0) { nx = -nx; ny = -ny; }   // label on the side away from the centre
      const off = G.loff || 8;
      let lx = mx + nx * off, ly = my + ny * off;
      if (G.lab && G.lab[k]) { lx += G.lab[k][0]; ly += G.lab[k][1]; }
      labels.push(sv('text', { x: lx, y: ly + 4, class: 'elab', 'data-key': k,
        style: `${MONO};font-size:11px;font-weight:700;text-anchor:middle;fill:${kind === 'rej' ? '#b3b6b7' : kind === 'A' || kind === 'add' ? '#1f618d' : 'var(--ink)'};paint-order:stroke;stroke:#fafafa;stroke-width:3px` }, String(w)));
    });
    G.V.forEach((id) => {
      const [x, y] = G.pos[id];
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': id });
      const dat = S.data && S.data[id];
      if (dat) for (const k in dat) g.setAttribute('data-' + k, dat[k] === null || dat[k] === undefined ? '' : dat[k]);
      const ring = S.ring && S.ring[id];
      g.appendChild(sv('circle', { r: R, style: `fill:${(S.fill && S.fill[id]) || '#fff'};stroke:${ring || 'var(--ink)'};stroke-width:${ring ? 3.2 : 1.6}` }));
      g.appendChild(sv('text', { y: 4.5, style: `${SERIF};font-size:13px;font-weight:600;text-anchor:middle;fill:var(--ink)` }, id));
      const m = S.meta && S.meta[id];
      if (m !== undefined && m !== null && m !== '') {
        const sd = (G.side && G.side[id]) || 'n';
        const mx = sd === 'e' ? R + 4 : sd === 'w' ? -R - 4 : 0, my = sd === 'n' ? -R - 5 : sd === 's' ? R + 13 : 4;
        g.appendChild(sv('text', { x: mx, y: my, class: 'meta', style: `${MONO};font-size:11.5px;font-weight:700;fill:var(--accent);text-anchor:${sd === 'e' ? 'start' : sd === 'w' ? 'end' : 'middle'}` }, String(m)));
      }
      svg.appendChild(g);
    });
    labels.forEach((l) => svg.appendChild(l));
  }

  /* ======================= MST-KRUSKAL (CLRS 21.2) ======================= */
  // verbatim CLRS 4e p. 594
  const KRUSKAL_CODE = [
    'MST-KRUSKAL(G, w)',
    '  A = ∅',
    '  for each vertex v ∈ G.V',
    '      MAKE-SET(v)',
    '  create a single list of the edges in G.E',
    '  sort the list of edges into monotonically increasing order by weight w',
    '  for each edge (u, v) taken from the sorted list in order',
    '      if FIND-SET(u) ≠ FIND-SET(v)',
    '          A = A ∪ {(u, v)}',
    '          UNION(u, v)',
    '  return A',
  ];
  function kruskalFrames(G) {
    const F = [], V = G.V, fig = G.key === 'fig211';
    const p = {}, rank = {}, col = {};
    let nextCol = 0, made = false, list = null, sorted = false, idx = -1, hot = null, wsum = 0;
    const Aset = [], rej = [];
    const rootOf = (v) => { while (p[v] !== v) v = p[v]; return v; };
    const findc = (v) => { if (p[v] !== v) p[v] = findc(p[v]); return p[v]; };
    const snap = (line, msg, o) => F.push(Object.assign({ G, line, msg, A: Aset.slice(), rej: rej.slice(), list: list && list.slice(), sorted, idx, hot, made, wsum,
      rep: made ? Object.fromEntries(V.map((v) => [v, rootOf(v)])) : {}, col: cp(col) }, o || {}));
    const setOf = (r) => `{${V.filter((v) => rootOf(v) === r).join(', ')}}`;
    snap(0, fig ? 'MST-KRUSKAL on the graph of Figure 21.1 (Figure 21.4). The disjoint-set forest uses union by rank and path compression (19.3).'
      : `MST-KRUSKAL on a random connected graph (${V.length} vertices, ${G.E.length} edges, distinct weights, so the MST is unique).`);
    snap(1, 'Line 1: A = ∅. A will always be a forest whose trees are the current disjoint sets.');
    V.forEach((v) => { p[v] = v; rank[v] = 0; });
    made = true;
    snap([2, 3], `Lines 2–3: MAKE-SET(v) for every vertex: ${V.length} one-vertex trees, each vertex its own representative.`);
    list = G.E.map(([u, v, w]) => ({ u, v, w, k: ekey(u, v) }));
    snap(4, `Line 4: one list of the ${list.length} edges of G.E (here in alphabetical order).`);
    list = list.map((e, i) => [e, i]).sort((x, y) => x[0].w - y[0].w || x[1] - y[1]).map((x) => x[0]);   // stable sort
    sorted = true;
    snap(5, fig ? 'Line 5: sort by weight; equal weights keep the list order, as in Figure 21.4: (c, i) < (f, g), (a, b) < (c, f), (c, d) < (h, i), (a, h) < (b, c).'
      : 'Line 5: sort the list into increasing order of weight w.');
    list.forEach((e, i) => {
      idx = i; hot = e.k;
      const tag = fig ? ` (Fig. 21.4(${FIG[i]}))` : '';
      const ru = findc(e.u), rv = findc(e.v);
      if (ru !== rv) {
        snap([6, 7], `Edge (${e.u}, ${e.v}), w = ${e.w}${tag}: FIND-SET(${e.u}) = ${ru} ≠ FIND-SET(${e.v}) = ${rv}. The endpoints lie in different trees, so (${e.u}, ${e.v}) is a light edge joining them.`);
        Aset.push(e.k); wsum += e.w;
        // UNION(u, v) = LINK(FIND-SET(u), FIND-SET(v)) as in 19.3
        let r, o;
        if (rank[ru] > rank[rv]) { p[rv] = ru; r = ru; o = rv; } else { p[ru] = rv; r = rv; o = ru; if (rank[ru] === rank[rv]) rank[rv]++; }
        col[r] = col[r] !== undefined ? col[r] : col[o] !== undefined ? col[o] : nextCol++;
        delete col[o];
        hot = null;
        snap([8, 9], `A = A ∪ {(${e.u}, ${e.v})} and UNION(${e.u}, ${e.v}): the two trees merge into ${setOf(r)} (representative ${r}). w(A) = ${wsum}.`, { just: e.k });
      } else {
        snap([6, 7], `Edge (${e.u}, ${e.v}), w = ${e.w}${tag}: FIND-SET(${e.u}) = FIND-SET(${e.v}) = ${ru}. Both endpoints are already in the tree ${setOf(ru)}.`);
        rej.push(e.k); hot = null;
        snap(6, `(${e.u}, ${e.v}) would close a cycle in A, so it is skipped (grey) and the loop takes the next edge.`, { just: e.k });
      }
    });
    idx = list.length; hot = null;
    const Ae = list.filter((e) => Aset.includes(e.k));
    snap(10, `Return A: ${Ae.length} = |V| − 1 edges, w(A) = ${wsum}${fig ? ' (Figure 21.4(n)). Prim’s algorithm (Figure 21.5) finds another MST of weight 37: (b, c) instead of (a, h).' : '.'}`, { done: true });
    return wrapMsgs(F);
  }

  A.panels['d07-kruskal'] = function (root) {
    root.style.minHeight = '420px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 98px 300px;gap:.65rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 21.1 / 21.4, or a random connected graph with distinct weights' });
    pick.append(A.el('option', { value: 'fig211' }, 'Fig. 21.1 / 21.4'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const wBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, wBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;background:transparent;border:0' });
    const setBox = A.el('div', { style: `height:3.6em;margin-top:.15rem;display:flex;flex-wrap:wrap;align-content:flex-start;overflow:hidden;${MONO};font-size:.85em` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[bar('#2e86c1'), 'in A'], [bar('var(--warn)', true), 'current edge'], [bar('#c8ccce', true), 'skipped (cycle)'],
      [dot(COMP_FILL[0]), 'colour = one tree (set)'], ['<b style="text-decoration:underline;margin-right:.2em">x</b>', 'representative']]);
    left.append(inp, gbox, setBox, keyBox);
    const mid = A.el('div', { class: 'card', style: 'padding:.35rem .3rem' });
    const side = A.el('div', { class: 'side', style: 'font-size:.9em' });
    const codeBox = A.el('div');
    side.append(codeBox);
    lay.append(left, mid, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = scaleG(f.G, 0.354, 22, 20);
        G.r = 11; G.loff = 7.5;
        const S = { fill: {}, ring: {}, ecls: {}, hot: f.hot, data: {} };
        f.A.forEach((k) => (S.ecls[k] = 'A'));
        f.rej.forEach((k) => (S.ecls[k] = 'rej'));
        G.V.forEach((v) => {
          const r = f.rep[v];
          S.fill[v] = r !== undefined && f.col[r] !== undefined ? COMP_FILL[f.col[r] % COMP_FILL.length] : '#fff';
          S.data[v] = { rep: r === undefined ? '' : r };
        });
        if (f.hot) { const [u, v] = f.hot.split('-'); S.ring[u] = S.ring[v] = 'var(--warn)'; }
        const svg = sv('svg', { viewBox: '0 0 302 126', preserveAspectRatio: 'xMidYMid meet' });
        drawWG(svg, G, S);
        gbox.replaceChildren(svg);
        A.codeView(codeBox, KRUSKAL_CODE, f.line);
        wBox.innerHTML = `w(A) = <b>${f.wsum}</b>`;
        // the disjoint sets
        if (!f.made) setBox.innerHTML = '<span class="counter" style="margin:.15rem 0">sets: created by MAKE-SET in lines 2–3</span>';
        else {
          const groups = {};
          G.V.forEach((v) => (groups[f.rep[v]] = groups[f.rep[v]] || []).push(v));
          setBox.innerHTML = '<span class="counter" style="margin:.15rem .25rem 0 0">sets</span>' + Object.keys(groups).sort((a, b) => (groups[a][0] < groups[b][0] ? -1 : 1)).map((r) =>
            pill('{' + groups[r].map((v) => (v === r ? `<u style="font-weight:700">${v}</u>` : v)).join(',') + '}', '',
              `margin:.08rem .1rem;padding:.02rem .3rem;font-size:.75em;${f.col[r] !== undefined ? `background:${COMP_FILL[f.col[r] % COMP_FILL.length]};` : ''}`, ` data-set="${groups[r].join('')}" data-rep="${r}"`)).join('');
        }
        // the edge list
        let html = `<div class="title" style="margin:0 0 .15rem;font-size:.85em;white-space:nowrap">${f.list ? (f.sorted ? 'sorted by w' : 'G.E (line 4)') : 'edge list'}</div>`;
        html += `<div style="height:${14 * 1.32}em;${MONO};font-size:.86em;line-height:1.32">`;
        if (!f.list) html += '<span class="counter" style="margin:0;white-space:normal">made in lines 4–5</span>';
        else f.list.forEach((e, i) => {
          const state = f.A.includes(e.k) ? 'A' : f.rej.includes(e.k) ? 'rej' : f.sorted && i === f.idx ? 'cur' : 'todo';
          const stl = state === 'A' ? 'color:#1f618d;font-weight:700' : state === 'rej' ? 'color:#aab0b5;text-decoration:line-through' : state === 'cur' ? 'background:#f9e79f;font-weight:700;border-radius:3px' : '';
          const mark = state === 'A' ? '✓' : state === 'rej' ? '✗' : state === 'cur' ? '◀' : '';
          html += `<div data-edge="${e.k}" data-state="${state}" style="display:flex;justify-content:space-between;padding:0 .15rem;${stl}"><span>(${e.u},${e.v})</span><span>${e.w}<span style="display:inline-block;width:1em;text-align:right">${mark}</span></span></div>`;
        });
        html += '</div>';
        mid.innerHTML = html;
      },
    });
    const run = (G) => st.load(kruskalFrames(G));
    pick.onchange = () => run(pick.value === 'fig211' ? FIG211 : randomWG());
    rnd.onclick = () => { pick.value = 'rand'; run(randomWG()); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG211);
  };

  /* ======================= MST-PRIM (CLRS 21.2) ======================= */
  // verbatim CLRS 4e p. 596
  const PRIM_CODE = [
    'MST-PRIM(G, w, r)',
    '  for each vertex u ∈ G.V',
    '      u.key = ∞',
    '      u.π = NIL',
    '  r.key = 0',
    '  Q = ∅',
    '  for each vertex u ∈ G.V',
    '      INSERT(Q, u)',
    '  while Q ≠ ∅',
    '      u = EXTRACT-MIN(Q)  // add u to the tree',
    '      for each vertex v in G.Adj[u]  // update keys of u’s non-tree neighbors',
    '          if v ∈ Q and w(u, v) < v.key',
    '              v.π = u',
    '              v.key = w(u, v)',
    '              DECREASE-KEY(Q, v, w(u, v))',
  ];
  const kstr = (x) => (x === Infinity ? '∞' : x === null || x === undefined ? '' : String(x));
  function primFrames(G, r) {
    const F = [], V = G.V, fig = G.key === 'fig211';
    const adj = {};
    V.forEach((v) => (adj[v] = []));
    G.E.forEach(([u, v, w]) => { adj[u].push([v, w]); adj[v].push([u, w]); });
    V.forEach((v) => adj[v].sort((x, y) => (x[0] < y[0] ? -1 : 1)));
    const key = {}, pi = {}, inQ = {};
    let Qmade = false, inited = false, u = null, v = null, hot = null, added = null, order = [];
    const snap = (line, msg, o) => F.push(Object.assign({ G, r, line, msg, key: cp(key), pi: cp(pi), inQ: cp(inQ), Qmade, inited, u, v, hot, added, order: order.slice(), chg: [] }, o || {}));
    snap(0, fig ? 'MST-PRIM(G, w, a) on the graph of Figure 21.1 (Figure 21.5). Adjacency lists in alphabetical order; EXTRACT-MIN breaks ties alphabetically.'
      : `MST-PRIM on a random connected graph (distinct weights), root r = ${r}. Adjacency lists in alphabetical order.`);
    V.forEach((x) => { key[x] = Infinity; pi[x] = null; });
    inited = true;
    snap([1, 2, 3], 'Lines 1–3: every vertex gets u.key = ∞ (no edge to the tree yet) and u.π = NIL.', { chg: V.map((x) => x + ':key') });
    key[r] = 0;
    snap(4, `Line 4: r.key = 0 for the root r = ${r}, so ${r} is extracted first.`, { chg: [r + ':key'] });
    V.forEach((x) => (inQ[x] = true));
    Qmade = true;
    snap([5, 6, 7], `Lines 5–7: Q = ∅, then INSERT every vertex: Q is a min-priority queue keyed on v.key.`);
    let j = 0;
    while (true) {
      const Qv = V.filter((x) => inQ[x]);
      v = null; hot = null;
      if (!Qv.length) break;
      Qv.sort((x, y) => key[x] - key[y] || (x < y ? -1 : 1));
      u = Qv[0];
      const ties = Qv.filter((x) => x !== u && key[x] === key[u]);
      inQ[u] = false; order.push(u); added = pi[u] ? ekey(u, pi[u]) : null;
      snap([8, 9], `Q ≠ ∅: u = EXTRACT-MIN(Q) = ${u} (key ${key[u]})${ties.length ? `, a tie with ${ties.join(', ')}: alphabetical order picks ${u}${fig ? ' as Figure 21.5(c) does' : ''}` : ''}. ` +
        (pi[u] ? `Edge (${pi[u]}, ${u}) joins A${fig ? ` (Fig. 21.5(${FIG[j]}))` : ''}.` : `${u} is the root${fig ? ' (Fig. 21.5(a))' : ''}.`));
      j++;
      for (const [x, w] of adj[u]) {
        v = x; hot = ekey(u, x);
        if (!inQ[x]) {
          snap([10, 11], `v = ${x}: ${x} ∉ Q (already in the tree), so (${u}, ${x}) is not considered.`);
        } else if (w < key[x]) {
          snap([10, 11], `v = ${x}: ${x} ∈ Q and w(${u}, ${x}) = ${w} < ${x}.key = ${kstr(key[x])}.`);
          const old = key[x];
          pi[x] = u; key[x] = w;
          snap([12, 13, 14], `${x}.π = ${u}, ${x}.key = ${w} (was ${kstr(old)}); DECREASE-KEY moves ${x} forward in Q.`, { chg: [x + ':key', x + ':pi'] });
        } else {
          snap([10, 11], `v = ${x}: ${x} ∈ Q but w(${u}, ${x}) = ${w} ≥ ${x}.key = ${key[x]}: no change.`);
        }
      }
    }
    u = null; added = null;
    const tot = V.filter((x) => pi[x]).reduce((s, x) => s + G.E.find((e) => ekey(e[0], e[1]) === ekey(x, pi[x]))[2], 0);
    snap(8, `Q = ∅: done. A = {(v, v.π)} has ${V.length - 1} edges, w(A) = ${tot}${fig ? ' (Figure 21.5(i)). Kruskal (Figure 21.4) uses (a, h) instead of (b, c), also weight 37.' : '.'} Extraction order: ${order.join(' ')}.`, { done: true });
    return wrapMsgs(F);
  }

  A.panels['d07-prim'] = function (root) {
    root.style.minHeight = '452px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 340px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 21.1 / 21.5 from root a, or a random connected graph with distinct weights' });
    pick.append(A.el('option', { value: 'fig211' }, 'Fig. 21.1 / 21.5, r = a'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const wBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, wBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;background:transparent;border:0' });
    const qrow = A.el('div', { style: `height:1.8em;display:flex;align-items:center;gap:1px;flex-wrap:nowrap;overflow:hidden;${MONO};font-size:.85em` });
    const tbox = A.el('div', { style: 'font-size:.86em' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[dot('#aed6f1', '#1a1a2e'), 'in tree'], [dot('#fdebd0', '#1a1a2e'), 'in Q'], ['<b style="color:var(--accent);margin-right:.2em">8</b>', 'v.key'],
      [bar('#2e86c1'), 'A'], [bar('#85c1e9', true), '(v, v.π), v ∈ Q'], [bar('var(--warn)', true), '(u, v)']]);
    left.append(inp, gbox, qrow, tbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'font-size:.9em' });
    const codeBox = A.el('div');
    side.append(codeBox);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = scaleG(f.G, 0.4, 34, 28);
        G.r = 11.5; G.loff = 8;
        const S = { fill: {}, ring: {}, ecls: {}, hot: f.hot, data: {}, meta: {} };
        G.V.forEach((x) => {
          S.fill[x] = !f.Qmade ? '#fff' : f.inQ[x] ? '#fdebd0' : '#aed6f1';
          if (f.inited) S.meta[x] = kstr(f.key[x]);
          if (f.pi[x]) S.ecls[ekey(x, f.pi[x])] = f.Qmade && !f.inQ[x] ? (ekey(x, f.pi[x]) === f.added && f.u === x && f.v === null ? 'add' : 'A') : 'cand';
          S.data[x] = { key: f.inited ? (f.key[x] === Infinity ? 'inf' : f.key[x]) : '', pi: f.pi[x] || '', inq: f.Qmade ? (f.inQ[x] ? 1 : 0) : '' };
        });
        if (f.u) S.ring[f.u] = '#e67e22';
        if (f.v) S.ring[f.v] = 'var(--accent2)';
        const svg = sv('svg', { viewBox: '0 0 360 156', preserveAspectRatio: 'xMidYMid meet' });
        drawWG(svg, G, S);
        gbox.replaceChildren(svg);
        A.codeView(codeBox, PRIM_CODE, f.line);
        const tot = G.V.filter((x) => f.pi[x] && f.Qmade && !f.inQ[x]).reduce((s, x) => s + G.E.find((e) => ekey(e[0], e[1]) === ekey(x, f.pi[x]))[2], 0);
        wBox.innerHTML = `w(A) = <b>${tot}</b>`;
        const Qv = G.V.filter((x) => f.Qmade && f.inQ[x]).sort((x, y) => f.key[x] - f.key[y] || (x < y ? -1 : 1));
        qrow.dataset.q = Qv.map((x) => x + ':' + kstr(f.key[x])).join(',');
        qrow.innerHTML = `<b style="color:var(--accent2);margin-right:.3rem;font-style:italic">Q</b>` +
          (!f.Qmade ? '<span class="counter" style="margin:0">not created yet (lines 5–7)</span>'
            : Qv.length ? Qv.map((x, i) => pill(`${x}:${kstr(f.key[x])}`, i === 0 ? 'on' : '', 'margin:0;padding:.02rem .28rem;font-size:.75em')).join('') : '<span>∅</span>') +
          (f.Qmade && Qv.length && Qv.length < 7 ? '<span class="counter" style="margin-left:auto;white-space:nowrap">sorted by key</span>' : '');
        const cls = {};
        f.chg.forEach((c) => { const [x, a] = c.split(':'); cls[(a === 'key' ? 0 : 1) + ',' + G.V.indexOf(x)] = 'cur'; });
        G.V.forEach((x, i) => { if (f.Qmade && !f.inQ[x] && !cls['0,' + i]) { cls['0,' + i] = 'done'; } });
        if (f.u) { const i = G.V.indexOf(f.u); cls['0,' + i] = cls['1,' + i] = 'path'; }
        A.tableView(tbox, { corner: 'v', cols: G.V, cls,
          rows: [{ head: 'v.key', cells: G.V.map((x) => (f.inited ? kstr(f.key[x]) : null)) }, { head: 'v.π', cells: G.V.map((x) => (f.inited ? f.pi[x] || 'NIL' : null)) }] });
      },
    });
    const run = (G, r) => st.load(primFrames(G, r));
    const runRand = () => { const G = randomWG(); run(G, G.V[rint(G.V.length)]); };
    pick.onchange = () => (pick.value === 'fig211' ? run(FIG211, 'a') : runRand());
    rnd.onclick = () => { pick.value = 'rand'; runRand(); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG211, 'a');
  };
})();
