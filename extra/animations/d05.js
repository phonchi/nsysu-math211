/* D05 Greedy algorithms:
   GREEDY-ACTIVITY-SELECTOR on the 11 activities of Figure 15.1 (CLRS 15.1),
   drawn as bars on a time axis as in Figure 15.2;
   HUFFMAN on the alphabet of Figure 15.4, step by step as in Figure 15.6
   (CLRS 15.3), ending with the tree of Figure 15.5(b), its codewords and cost.
   Arrays are 1-indexed as in the pseudocode. */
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
  const sub = (v, j) => `${v}<sub style="line-height:0">${j}</sub>`;
  const ai = (i) => sub('a', i);
  const pill = (s, cls) => `<span class="pill${cls ? ' ' + cls : ''}">${s}</span>`;
  const randInt = (lo, hi) => lo + Math.floor(Math.random() * (hi - lo + 1));
  const parseNums = (s, max) => s.split(/[\s,;:]+/).filter(Boolean).map(Number).filter((x) => Number.isInteger(x)).slice(0, max);

  /* ======================= GREEDY-ACTIVITY-SELECTOR (CLRS 15.1) ======================= */
  const ACT_CODE = [
    'GREEDY-ACTIVITY-SELECTOR(s, f, n)',
    '  A = {a₁}',
    '  k = 1',
    '  for m = 2 to n',
    '      if s[m] ≥ f[k]  // is aₘ in Sₖ?',
    '          A = A ∪ {aₘ}  // yes, so choose it',
    '          k = m  // and continue from there',
    '  return A',
  ];
  const FIG151 = { s: [1, 3, 0, 5, 3, 5, 6, 7, 8, 2, 12], f: [4, 5, 6, 7, 9, 9, 10, 11, 12, 14, 16] };
  const setStr = (A0) => `{${A0.map(ai).join(', ')}}`;

  function activityFrames(s0, f0, fig) {
    const n = s0.length, s = [null].concat(s0), f = [null].concat(f0), F = [];
    const state = Array(n + 1).fill('pend');
    let Aset = [], k = null, m = null;
    const snap = (line, msg, o) => F.push(Object.assign({ n, s, f, state: state.slice(), A: Aset.slice(), k, m, line, msg, cmp: null }, o || {}));
    snap(0, `GREEDY-ACTIVITY-SELECTOR(s, f, ${n}) on ${fig ? 'the 11 activities of Figure 15.1' : `${n} random activities`}, sorted by finish time: ` +
      `f${sub('', 1)} ≤ f${sub('', 2)} ≤ ... ≤ f${sub('', n)}. Activity ${ai('i')} occupies [s${sub('', 'i')}, f${sub('', 'i')}).`);
    Aset = [1]; state[1] = 'sel';
    snap(1, `A = {${ai(1)}}: the greedy choice. ${ai(1)} finishes first (f[1] = ${f[1]}), so it belongs to some maximum-size subset (Theorem 15.1).`);
    k = 1;
    snap(2, `k = 1: ${ai(1)} is the most recent addition to A. Every later activity must start at or after f[k] = ${f[1]} (the red line).`);
    for (m = 2; m <= n; m++) {
      snap(3, `m = ${m}: is ${ai(m)} = [${s[m]}, ${f[m]}) in S${sub('', k)}, the activities that start after ${ai(k)} finishes at f[${k}] = ${f[k]}?`);
      if (s[m] >= f[k]) {
        snap(4, `s[${m}] = ${s[m]} ≥ f[${k}] = ${f[k]}: ${ai(m)} is compatible with all of A, and as the first activity of S${sub('', k)} to finish it is chosen.`, { cmp: 'yes' });
        Aset.push(m); state[m] = 'sel';
        snap(5, `A = A ∪ {${ai(m)}} = ${setStr(Aset)}.`, { cmp: 'yes' });
        k = m;
        snap(6, `k = ${m}: now f[k] = ${f[m]} is the largest finish time in A (equation (15.3)); later activities are compared with it.`);
      } else {
        state[m] = 'rej';
        snap(4, `s[${m}] = ${s[m]} < f[${k}] = ${f[k]}: ${ai(m)} overlaps ${ai(k)}, so it is not in S${sub('', k)}. Rejected (grey); k stays ${k}.`, { cmp: 'no' });
      }
    }
    m = null;
    snap(7, `return A = ${setStr(Aset)}: |A| = ${Aset.length} mutually compatible activities, a maximum-size subset` +
      (fig ? ` (another one is {${[2, 4, 9, 11].map(ai).join(', ')}}).` : `, found in Θ(n) time after sorting.`));
    F.forEach((x) => (x.msg = `<span>${x.msg}</span>`));
    return F;
  }

  const ACT_STYLE = {
    pend: 'fill:#fff;stroke:#aab2b9;stroke-width:1.5',
    cand: 'fill:#f9e79f;stroke:#d4ac0d;stroke-width:2.5',
    sel: 'fill:#a9dfbf;stroke:#1e8449;stroke-width:2',
    rej: 'fill:#e5e8e8;stroke:#c3c8cc;stroke-width:1.5',
  };

  function activityChart(host, fr) {
    const W = 380, H = 262, X0 = 86, X1 = 364, T = 16, ux = (X1 - X0) / T;
    const RY = 22, RH = 19.5, BH = 13, NR = 11;
    const tx = (t) => X0 + t * ux;
    const cy = (i) => RY + (i - 0.5) * RH;
    const axisY = RY + NR * RH + 4;
    const svg = sv('svg', { viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'xMidYMid meet', 'data-n': fr.n });
    const txt = (x, y, t, st) => svg.appendChild(sv('text', { x, y, style: `${MONO};font-size:11px;${st || ''}` }, t));
    // candidate row band
    if (fr.m) svg.appendChild(sv('rect', { x: 0, y: cy(fr.m) - RH / 2, width: W, height: RH, rx: 3, style: 'fill:var(--highlight)' }));
    // time grid
    for (let t = 0; t <= T; t++) {
      svg.appendChild(sv('line', { x1: tx(t), y1: RY - 2, x2: tx(t), y2: axisY, style: `stroke:${t % 2 ? '#f0ede6' : '#e2ddd2'};stroke-width:1` }));
      txt(tx(t), axisY + 13, String(t), 'font-size:9.5px;fill:var(--muted);text-anchor:middle');
    }
    svg.appendChild(sv('line', { x1: X0, y1: axisY, x2: X1, y2: axisY, style: 'stroke:var(--muted);stroke-width:1.2' }));
    txt(X1 + 8, axisY + 4, 't', 'font-size:10px;fill:var(--muted);font-style:italic');
    // column heads
    txt(8, 13, 'i', 'font-weight:700;fill:var(--accent2)');
    txt(50, 13, 's', 'font-weight:700;fill:var(--accent2);text-anchor:middle;font-style:italic');
    txt(72, 13, 'f', 'font-weight:700;fill:var(--accent2);text-anchor:middle;font-style:italic');
    for (let i = 1; i <= fr.n; i++) {
      const y = cy(i), st = fr.m === i && fr.state[i] === 'pend' ? 'cand' : fr.state[i];   // grey once rejected, green once chosen
      const bold = fr.m === i || fr.k === i ? 'font-weight:700;' : '';
      const col = st === 'rej' ? 'fill:#aab2b9;' : 'fill:var(--ink);';
      const lab = sv('text', { x: 8, y: y + 4, style: `${MONO};font-size:11px;${bold}${col}` }, 'a');
      lab.appendChild(sv('tspan', { dy: 3, style: 'font-size:8.5px' }, String(i)));
      svg.appendChild(lab);
      txt(50, y + 4, String(fr.s[i]), `text-anchor:middle;${bold}${col}`);
      txt(72, y + 4, String(fr.f[i]), `text-anchor:middle;${bold}${col}`);
      svg.appendChild(sv('rect', { x: tx(fr.s[i]), y: y - BH / 2, width: (fr.f[i] - fr.s[i]) * ux, height: BH, rx: 3,
        style: ACT_STYLE[st], class: 'act', 'data-i': i, 'data-s': fr.s[i], 'data-f': fr.f[i], 'data-state': st }));
      const tag = fr.k === i ? 'k' : fr.m === i ? 'm' : '';
      if (tag) txt(tx(fr.f[i]) + 4, y + 4, tag, `font-weight:700;fill:${tag === 'k' ? '#1e8449' : 'var(--accent)'}`);
    }
    if (fr.k) {   // f[k]: everything chosen later must start at or after this line
      const x = tx(fr.f[fr.k]);
      svg.appendChild(sv('line', { x1: x, y1: RY - 4, x2: x, y2: axisY, style: 'stroke:var(--accent);stroke-width:1.8;stroke-dasharray:5 3' }));
      const lx = Math.min(Math.max(x, X0 + 26), W - 30);
      txt(lx, 13, `f[k] = ${fr.f[fr.k]}`, 'font-size:10.5px;font-weight:700;fill:var(--accent);text-anchor:middle');
    }
    if (fr.cmp && fr.m) {   // the test of line 4: s[m] against f[k]
      const y = cy(fr.m), xs = tx(fr.s[fr.m]), xf = tx(fr.f[fr.k]);
      const c = fr.cmp === 'yes' ? '#1e8449' : 'var(--accent)';
      if (xs !== xf) svg.appendChild(sv('line', { x1: xf, y1: y, x2: xs, y2: y, style: `stroke:${c};stroke-width:2.5` }));
      svg.appendChild(sv('circle', { cx: xs, cy: y, r: 4, style: `fill:${c};stroke:#fff;stroke-width:1` }));
    }
    host.replaceChildren(svg);
  }

  function randomActivities() {
    const n = randInt(8, 10), v = [];
    for (let t = 0; t < n; t++) {
      const s = randInt(0, 13), f = Math.min(15, s + randInt(1, 5));
      v.push([s, f]);
    }
    v.sort((p, q) => p[1] - q[1] || p[0] - q[0]);   // by finish time; ties by start time
    return { s: v.map((p) => p[0]), f: v.map((p) => p[1]) };
  }

  A.panels['d05-activity'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 348px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 15.1 or 8 to 10 random activities (sorted by finish time)' });
    pick.append(A.el('option', { value: 'fig151' }, 'Fig. 15.1'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, rnd);
    const chart = A.el('div', { class: 'gcanvas', style: 'margin-top:.3rem;background:transparent;border:0' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.5rem' });
    keyBox.innerHTML = '<span><i style="background:#fff"></i>unexamined</span><span><i style="background:#f9e79f;border-color:#d4ac0d"></i>candidate m</span>' +
      '<span><i style="background:#a9dfbf;border-color:#1e8449"></i>in A</span><span><i style="background:#e5e8e8"></i>rejected</span>' +
      '<span><i style="background:var(--accent);border-color:var(--accent)"></i>f[k]</span>';
    left.append(inp, chart, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.5rem;font-size:.95em' });
    const code = A.el('div');
    const card = A.el('div', { class: 'card', style: 'min-height:5.6em' });
    side.append(code, card);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        activityChart(chart, f);
        A.codeView(code, ACT_CODE, f.line);
        const sel = f.A.length ? f.A.map((i) => pill(ai(i), 'ok')).join('') : '<span class="counter">∅</span>';
        card.innerHTML = `<div class="title">Selected set A (|A| = ${f.A.length})</div><div class="aset" data-a="${f.A.join(',')}">${sel}</div>` +
          `<div style="margin-top:.25rem">${pill('k = ' + (f.k === null ? '–' : f.k), f.line === 6 ? 'on' : '')}` +
          `${pill('m = ' + (f.m === null ? '–' : f.m), f.line === 3 ? 'on' : '')}` +
          `${pill('f[k] = ' + (f.k === null ? '–' : f.f[f.k]))}</div>`;
      },
    });
    const run = (d, fig) => st.load(activityFrames(d.s, d.f, fig));
    pick.onchange = () => (pick.value === 'fig151' ? run(FIG151, true) : run(randomActivities(), false));
    rnd.onclick = () => { pick.value = 'rand'; run(randomActivities(), false); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    root._load = (s, f) => { pick.value = 'rand'; run({ s, f }, false); };   // for testing fixed instances
    run(FIG151, true);
  };

  /* ======================= HUFFMAN (CLRS 15.3) ======================= */
  const HUF_CODE = [
    'HUFFMAN(C)',
    '  n = |C|',
    '  Q = C',
    '  for i = 1 to n - 1',
    '      allocate a new node z',
    '      x = EXTRACT-MIN(Q)',
    '      y = EXTRACT-MIN(Q)',
    '      z.left = x',
    '      z.right = y',
    '      z.freq = x.freq + y.freq',
    '      INSERT(Q, z)',
    '  return EXTRACT-MIN(Q)  // the root of the tree is the only node left',
  ];
  const FIG154 = [45, 13, 12, 16, 9, 5];   // a, b, c, d, e, f (thousands)
  const LETTERS = 'abcdef';
  const TIE = 'Equal freq: the node that entered Q first comes out first (leaves in letter order, then new nodes in order of creation).';

  /* Nodes: {id, ch (null for an internal node), freq, left, right, seq}.
     Q is kept sorted by (freq, seq): seq is the insertion order, the tie-break rule. */
  function huffmanFrames(freqs, fig) {
    const n = freqs.length, N = [], F = [];
    const key = (a, b) => N[a].freq - N[b].freq || N[a].seq - N[b].seq;
    let seq = 0;
    freqs.forEach((v, t) => N.push({ id: t, ch: LETTERS[t], freq: v, left: null, right: null, seq: seq++ }));
    const name = (id) => (N[id].ch ? `${N[id].ch}:${N[id].freq}` : String(N[id].freq));
    let Q = [], forest = N.map((x) => x.id), x = null, y = null, z = null, iter = null, zPending = false;
    const depthOf = (id) => (N[id].ch ? 0 : 1 + Math.max(depthOf(N[id].left), depthOf(N[id].right)));
    const snap = (line, msg, o) => F.push(Object.assign({ n, N, Q: Q.slice(), forest: forest.slice(), x, y, z, iter, zPending, line, msg, codes: null, fig }, o || {}));
    const qStr = () => `⟨${Q.map(name).join(', ')}⟩`;
    const figTag = (t) => (fig ? ` (Fig. 15.6(${t}))` : '');
    snap(0, `HUFFMAN(C) on ${fig ? 'the alphabet of Figure 15.4 (frequencies in thousands)' : `C = {${N.map((t) => name(t.id)).join(', ')}}`}: ` +
      `build the code tree bottom up by ${n - 1} merge${n === 2 ? '' : 's'}.`);
    snap(1, `n = |C| = ${n}: ${n} leaves, so ${n - 1} merge${n === 2 ? '' : 's'}.${fig ? ` The tree will have ${n - 1} internal nodes.` : ' ' + TIE}`);
    Q = N.map((t) => t.id).sort(key);
    forest = Q.slice();
    snap(2, `Q = C, a min-priority queue keyed on freq: Q = ${qStr()}.${figTag('a')}${fig ? '' : ' Equal freq: first into Q, first out.'}`);
    for (let i = 1; i <= n - 1; i++) {
      iter = i; x = y = z = null; zPending = true;
      snap([3, 4], `i = ${i} (of n - 1 = ${n - 1}): allocate a new node z. The two least frequent trees are at the front of Q.`);
      const tie = () => (Q.length > 1 && N[Q[0]].freq === N[Q[1]].freq ? ` (tie with ${name(Q[1])}: ${name(Q[0])} goes first by the tie rule)` : '');
      const tie1 = tie();
      x = Q.shift();
      snap(5, `x = EXTRACT-MIN(Q) = ${name(x)}${tie1}: the least frequent tree.`);
      const tie2 = tie();
      y = Q.shift();
      snap(6, `y = EXTRACT-MIN(Q) = ${name(y)}${tie2}. Now Q = ${Q.length ? qStr() : '∅'}.`);
      z = N.length;
      N.push({ id: z, ch: null, freq: N[x].freq + N[y].freq, left: x, right: y, seq: seq++ });
      zPending = false;
      forest = [z].concat(Q);
      snap([7, 8, 9], `z.left = x = ${name(x)}, z.right = y = ${name(y)}, z.freq = ${N[x].freq} + ${N[y].freq} = ${N[z].freq}.`);
      Q.push(z); Q.sort(key);
      forest = Q.slice();
      x = y = null;
      snap(10, `INSERT(Q, z): Q = ${qStr()}.${figTag('bcdef'[i - 1] || '')}${Q.length === 1 ? ' One tree is left.' : ''}`);
    }
    iter = null; x = y = null;
    const root = Q.shift();
    z = null;
    snap(11, `return EXTRACT-MIN(Q) = the root ${N[root].freq}${fig ? ' (Fig. 15.6(f) = Fig. 15.5(b))' : ''}. Each left edge is labelled 0, each right edge 1.`, { root });
    const codes = {};
    const walk = (id, c) => { if (N[id].ch) codes[N[id].ch] = c; else { walk(N[id].left, c + '0'); walk(N[id].right, c + '1'); } };
    walk(root, '');
    const B = N.filter((t) => t.ch).reduce((acc, t) => acc + t.freq * codes[t.ch].length, 0);
    const terms = N.filter((t) => t.ch).map((t) => `${t.freq}·${codes[t.ch].length}`).join(' + ');
    const fixedLen = Math.ceil(Math.log2(n));
    const total = freqs.reduce((p, q) => p + q, 0);
    snap(11, `Codeword = path from the root. B(T) = Σ c.freq·d<sub style="line-height:0">T</sub>(c) = ${terms} = ${B}` +
      (fig ? ` thousand bits = 224,000 bits, vs. 300,000 with 3-bit codewords.` : ` bits, vs. ${fixedLen}·${total} = ${fixedLen * total} with ${fixedLen}-bit codewords.`),
    { root, codes, B, depth: depthOf(root) });
    F.forEach((t) => { t.msg = `<span>${t.msg}</span>`; t.maxDepth = depthOf(root); });
    return F;
  }

  /* Lay out the trees of the forest left to right; each leaf gets one slot, an internal
     node sits midway between its children; depth d is drawn at row d. */
  function huffmanForest(host, fr) {
    const W = 380, H = 232, top = 34, LW = 40, LH = 20, R = 14;
    const N = fr.N, D = Math.max(1, fr.maxDepth);
    const dy = Math.min(44, (H - top - 34) / D);   // fixed for the whole run: room for the deepest final leaf and its codeword
    const roots = fr.forest;
    const gap = 10, nLeaves = fr.n;
    const slot = Math.min(64, (W - 8 - gap * (roots.length - 1)) / nLeaves);
    const width = slot * nLeaves + gap * (roots.length - 1);
    let cur = (W - width) / 2;
    const pos = {};
    const place = (id, d) => {
      const nd = N[id];
      if (nd.ch) { pos[id] = { x: cur + slot / 2, d }; cur += slot; return; }
      place(nd.left, d + 1); place(nd.right, d + 1);
      pos[id] = { x: (pos[nd.left].x + pos[nd.right].x) / 2, d };
    };
    roots.forEach((r) => { place(r, 0); cur += gap; });
    const Y = (d) => top + d * dy;
    const svg = sv('svg', { viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'xMidYMid meet' });
    const done = !!fr.codes;
    const inSub = (id, r) => r !== null && r !== undefined && (id === r || (!N[r].ch && (inSub(id, N[r].left) || inSub(id, N[r].right))));
    const drawn = Object.keys(pos).map(Number);
    // edges with 0/1 labels
    drawn.forEach((id) => {
      const nd = N[id];
      if (nd.ch) return;
      [[nd.left, '0'], [nd.right, '1']].forEach(([c, b]) => {
        const p = pos[id], q = pos[c];
        const x1 = p.x, y1 = Y(p.d) + R, x2 = q.x, y2 = Y(q.d) - (N[c].ch ? LH / 2 : R);
        const hot = id === fr.z && !done;
        svg.appendChild(sv('line', { x1, y1, x2, y2, class: 'g-edge' + (hot ? ' tree' : ''), style: 'stroke-width:' + (hot ? 3 : 2) }));
        const mx = (x1 + x2) / 2 + (b === '0' ? -7 : 7), my = (y1 + y2) / 2 + 2;
        svg.appendChild(sv('text', { x: mx, y: my, style: `${MONO};font-size:10.5px;font-weight:700;fill:var(--accent2);text-anchor:middle` }, b));
      });
    });
    // nodes
    drawn.forEach((id) => {
      const nd = N[id], p = pos[id], y = Y(p.d);
      let fill = nd.ch ? 'var(--card)' : '#fff', stroke = 'var(--ink)', sw = 2, tag = '';
      if (id === fr.x || inSub(id, fr.x)) { stroke = 'var(--accent)'; sw = id === fr.x ? 3 : 2; }
      if (id === fr.y || inSub(id, fr.y)) { stroke = 'var(--accent)'; sw = id === fr.y ? 3 : 2; }
      if (id === fr.x) { fill = '#f5b7b1'; tag = 'x'; }
      if (id === fr.y) { fill = '#f5b7b1'; tag = 'y'; }
      if (id === fr.z && !done) { fill = '#a9dfbf'; stroke = '#1e8449'; sw = 3; tag = 'z'; }
      if (done && id === fr.root) tag = 'root';
      const g = sv('g', { transform: `translate(${p.x},${y})`, class: 'hnode', 'data-id': id, 'data-freq': nd.freq, 'data-ch': nd.ch || '', 'data-depth': p.d });
      if (nd.ch) g.appendChild(sv('rect', { x: -LW / 2, y: -LH / 2, width: LW, height: LH, rx: 2, style: `fill:${fill};stroke:${stroke};stroke-width:${sw}` }));
      else g.appendChild(sv('circle', { r: R, style: `fill:${fill};stroke:${stroke};stroke-width:${sw}` }));
      g.appendChild(sv('text', { y: 4, style: `${MONO};font-size:${nd.ch ? 11.5 : 11}px;font-weight:700;text-anchor:middle;fill:var(--ink)` }, nd.ch ? `${nd.ch}:${nd.freq}` : String(nd.freq)));
      if (tag) {   // above a root; beside a child (outside its parent's edge) so the edge stays clear
        const isRoot = roots.includes(id), half = nd.ch ? LW / 2 : R;
        const side = isRoot ? 0 : (drawn.some((q) => !N[q].ch && N[q].left === id) ? -1 : 1);
        g.appendChild(sv('text', { x: side * (half + 4), y: isRoot ? -(nd.ch ? LH / 2 : R) - 5 : 4,
          style: `${MONO};font-size:11px;font-weight:700;text-anchor:${side < 0 ? 'end' : side > 0 ? 'start' : 'middle'};fill:${tag === 'z' ? '#1e8449' : 'var(--accent)'}` }, tag));
      }
      if (done && nd.ch) g.appendChild(sv('text', { y: LH / 2 + 12, class: 'cw', style: `${MONO};font-size:10.5px;font-weight:700;text-anchor:middle;fill:var(--accent2)` }, fr.codes[nd.ch]));
      svg.appendChild(g);
    });
    if (fr.zPending) svg.appendChild(sv('text', { x: W - 4, y: H - 6, style: `${MONO};font-size:11px;font-weight:700;text-anchor:end;fill:#1e8449` }, 'z allocated'));
    host.replaceChildren(svg);
  }

  function randomFreqs() {
    const n = randInt(5, 6), v = [];
    for (let t = 0; t < n; t++) v.push(randInt(1, 30));
    return v;
  }

  A.panels['d05-huffman'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 328px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0;gap:.3rem;flex-wrap:nowrap' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 15.4, or your own frequencies for a, b, c, ... (2 to 6 integers from 1 to 99)', style: 'max-width:7.6em' });
    pick.append(A.el('option', { value: 'fig154' }, 'Fig. 15.4'), A.el('option', { value: 'rand' }, 'random'));
    const field = A.el('input', { type: 'text', value: FIG154.join(' '), size: '15', style: 'min-width:0;flex:1 1 auto;font-size:.74em;padding:.25rem .3rem', 'aria-label': 'frequencies of a, b, c, ...',
      title: 'frequencies of a, b, c, ... (2 to 6 integers from 1 to 99), then Load' });
    const load = A.el('button', { class: 'btn reset', type: 'button' }, 'Load');
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, field, load, rnd);
    const qrow = A.el('div', { style: `margin-top:.3rem;height:1.8em;display:flex;align-items:center;flex-wrap:nowrap;white-space:nowrap;${MONO};font-size:.95em` });
    const forestBox = A.el('div', { class: 'gcanvas', style: 'margin-top:.1rem;background:transparent;border:0' });
    left.append(inp, qrow, forestBox);
    const side = A.el('div', { class: 'side', style: 'gap:.45rem;font-size:.95em' });
    const code = A.el('div');
    const card = A.el('div', { class: 'card', style: 'padding:.4rem .6rem' });
    side.append(code, card);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        huffmanForest(forestBox, f);
        A.codeView(code, HUF_CODE, f.line);
        const nm = (id) => (f.N[id].ch ? `${f.N[id].ch}:${f.N[id].freq}` : String(f.N[id].freq));
        const qp = (t, cls) => `<span class="pill${cls ? ' ' + cls : ''}" style="margin:0 .12rem">${t}</span>`;
        let q = `<b style="color:var(--accent2);margin-right:.3rem">Q</b>`;
        q += f.line === 0 || f.line === 1 ? '<span class="counter" style="margin:0">not built yet</span>'
          : f.Q.length ? f.Q.map((id) => qp(nm(id), id === f.z && f.line === 10 ? 'on' : '')).join('') : '<span class="counter" style="margin:0">∅</span>';
        if (f.x !== null) q += `<span class="counter" style="margin-left:auto">x${f.y !== null ? ', y' : ''} extracted</span>`;
        qrow.innerHTML = q;
        qrow.dataset.q = f.line <= 1 ? '' : f.Q.map(nm).join(',');
        // codewords as in Figure 15.4's last row, two rows of three, then the cost
        const cw = f.N.filter((t) => t.ch).map((t) => `<span data-ch="${t.ch}" data-code="${f.codes ? f.codes[t.ch] : ''}">` +
          `<b>${t.ch}</b> = <span style="color:${f.codes ? 'var(--accent3);font-weight:700' : 'var(--muted)'}">${f.codes ? f.codes[t.ch] : '?'}</span></span>`).join('');
        card.innerHTML = `<div class="title" style="margin-bottom:.1rem">Codewords (0 = left, 1 = right)</div>` +
          `<div style="display:grid;grid-template-columns:repeat(3,1fr);gap:0 .4rem;${MONO};font-size:.92em;height:2.9em;align-content:start">${cw}</div>` +
          `<div class="cost" data-b="${f.codes ? f.B : ''}" style="white-space:nowrap">${f.codes ? `B(T) = <b>${f.B}</b>${f.fig ? ' thousand bits' : ' bits'}`
            : '<span style="color:var(--muted)">B(T) = Σ c.freq · d<sub style="line-height:0">T</sub>(c)</span>'}</div>`;
      },
    });
    const run = (v, fig) => { field.value = v.join(' '); st.load(huffmanFrames(v, fig)); };
    pick.onchange = () => (pick.value === 'fig154' ? run(FIG154, true) : run(randomFreqs(), false));
    rnd.onclick = () => { pick.value = 'rand'; run(randomFreqs(), false); };
    load.onclick = () => {
      const v = parseNums(field.value, 6).filter((t) => t >= 1 && t <= 99);
      if (v.length < 2) return;
      const fig = v.join(',') === FIG154.join(',');
      pick.value = fig ? 'fig154' : 'rand';
      run(v, fig);
    };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    root._load = (v) => { pick.value = 'rand'; run(v, false); };   // for testing fixed instances
    run(FIG154, true);
  };
})();
