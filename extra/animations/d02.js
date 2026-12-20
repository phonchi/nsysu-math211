/* D02 Recurrences and divide and conquer:
   the recursion-tree method for T(n) = aT(n/b) + f(n) (CLRS 2.3.2 Figure 2.5,
   4.4 Figures 4.1 and 4.2, Strassen's recurrence (4.10));
   counting inversions with a modified MERGE (CLRS Problem 2-4(d); KT 5.3). */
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
  /* SVG text with ^{...} (superscript) and _{...} (subscript) runs; shifted
     with dy (baseline-shift is not supported by every browser) */
  function rich(x, y, s, attrs) {
    const t = sv('text', Object.assign({ x, y }, attrs || {}));
    const re = /([\^_])\{([^}]*)\}/g;
    let last = 0, m, cur = 0;            // cur: baseline offset in em of the base font
    const run = (txt, kind) => {
      const off = kind === '^' ? -0.36 : kind === '_' ? 0.22 : 0, sc = kind ? 0.75 : 1;
      const a = {};
      if (off !== cur) a.dy = ((off - cur) / sc).toFixed(3) + 'em';
      if (kind) a['font-size'] = '75%';
      cur = off;
      t.appendChild(sv('tspan', a, txt));
    };
    while ((m = re.exec(s))) {
      if (m.index > last) run(s.slice(last, m.index), '');
      run(m[2], m[1]);
      last = re.lastIndex;
    }
    if (last < s.length) run(s.slice(last), '');
    return t;
  }

  /* ======================= Recursion tree ======================= */
  const DMAX = 3;   // deepest level drawn node by node (levels 0..3)
  const pw = (b, i) => Math.pow(b, i);
  const RT = {
    merge: {
      label: 'T(n) = 2T(n/2) + cn  (merge sort, Figure 2.5)',
      a: 2, b: 2, kind: 'equal', rec: 'T(n) = 2T(n/2) + cn',
      cost: (i) => (i ? `cn/${pw(2, i)}` : 'cn'),
      sub: (i) => (i ? `T(n/${pw(2, i)})` : 'T(n)'),
      rows: [['1', 'cn', 'cn'], ['2', 'cn/2', 'cn'], ['4', 'cn/4', 'cn'], ['8', 'cn/8', 'cn'],
        ['2<sup>i</sup>', 'cn/2<sup>i</sup>', 'cn'], ['n', 'Θ(1)', 'Θ(n)']],
      height: 'lg n', heightHtml: 'lg n', levels: 'lg n + 1',
      leavesSvg: '2^{lg n} = n leaves', leavesHtml: '2<sup>lg n</sup> = n',
      sum: 'cn lg n + Θ(n)', verdict: 'Θ(n lg n)',
      msgs: {
        root: 'Expand T(n): the root costs cn for dividing and combining; its 2 children are subproblems T(n/2).',
        d1: 'Depth 1: 2 nodes, each costing cn/2. Level total: 2 · cn/2 = cn.',
        d2: 'Depth 2: 4 nodes of cost cn/4. Doubling and halving cancel: the level costs cn again.',
        d3: 'Depth i: 2<sup>i</sup> nodes of cost cn/2<sup>i</sup>, so every level above the leaves costs cn.',
        height: 'Sizes halve at each level and reach 1 when n/2<sup>i</sup> = 1, i.e. at depth lg n: lg n + 1 levels.',
        leaves: 'The bottom level has 2<sup>lg n</sup> = n leaves, each Θ(1): Θ(n) in total.',
        sum: 'Add the levels: lg n levels of cost cn, plus Θ(n) for the leaves: cn lg n + Θ(n).',
        verdict: 'Every level costs the same, so the total is (cost per level) × (number of levels): T(n) = Θ(n lg n).',
      },
    },
    fig41: {
      label: 'T(n) = 3T(n/4) + cn²  (Figure 4.1)',
      a: 3, b: 4, kind: 'dec', rec: 'T(n) = 3T(n/4) + cn²',
      cost: (i) => (i ? `c(n/${pw(4, i)})²` : 'cn²'),
      sub: (i) => (i ? `T(n/${pw(4, i)})` : 'T(n)'),
      rows: [['1', 'cn<sup>2</sup>', 'cn<sup>2</sup>'], ['3', 'c(n/4)<sup>2</sup>', '(3/16)cn<sup>2</sup>'],
        ['9', 'c(n/16)<sup>2</sup>', '(3/16)<sup>2</sup>cn<sup>2</sup>'], ['27', 'c(n/64)<sup>2</sup>', '(3/16)<sup>3</sup>cn<sup>2</sup>'],
        ['3<sup>i</sup>', 'c(n/4<sup>i</sup>)<sup>2</sup>', '(3/16)<sup>i</sup>cn<sup>2</sup>'],
        ['n<sup>log<sub>4</sub>3</sup>', 'Θ(1)', 'Θ(n<sup>log<sub>4</sub>3</sup>)']],
      height: 'log_{4} n', heightHtml: 'log<sub>4</sub> n', levels: 'log<sub>4</sub> n + 1',
      leavesSvg: '3^{log₄ n} = n^{log₄ 3} leaves', leavesHtml: '3<sup>log<sub>4</sub> n</sup> = n<sup>log<sub>4</sub> 3</sup>',
      sum: '&lt; (16/13)cn<sup>2</sup> + Θ(n<sup>log<sub>4</sub>3</sup>)',
      verdict: 'O(n<sup>2</sup>)',
      msgs: {
        root: 'Expand T(n): the root costs cn²; its 3 children are subproblems T(n/4).',
        d1: 'Depth 1: 3 nodes, each costing c(n/4)². Level total: 3c(n/4)² = (3/16)cn².',
        d2: 'Depth 2: 9 nodes of cost c(n/16)². Level total: (3/16)²cn².',
        d3: 'Depth i: 3<sup>i</sup> nodes of cost c(n/4<sup>i</sup>)², so level i costs (3/16)<sup>i</sup>cn².',
        height: 'Sizes shrink by a factor of 4 and reach 1 when n/4<sup>i</sup> = 1, i.e. at depth log<sub>4</sub> n: log<sub>4</sub> n + 1 levels.',
        leaves: 'The bottom level has 3<sup>log<sub>4</sub> n</sup> = n<sup>log<sub>4</sub> 3</sup> leaves, each Θ(1): Θ(n<sup>log<sub>4</sub> 3</sup>) in total.',
        sum: 'The level costs form a decreasing geometric series, bounded by (16/13)cn² (equation (A.7)).',
        verdict: 'Decreasing geometric series: the root dominates. T(n) = O(n²), and Θ(n²): the top-level call alone contributes Θ(n²).',
      },
    },
    strassen: {
      label: 'T(n) = 7T(n/2) + cn²  (Strassen, (4.10))',
      a: 7, b: 2, kind: 'inc', rec: 'T(n) = 7T(n/2) + cn²',
      cost: (i) => (i ? `c(n/${pw(2, i)})²` : 'cn²'),
      sub: (i) => (i ? `T(n/${pw(2, i)})` : 'T(n)'),
      rows: [['1', 'cn<sup>2</sup>', 'cn<sup>2</sup>'], ['7', 'c(n/2)<sup>2</sup>', '(7/4)cn<sup>2</sup>'],
        ['49', 'c(n/4)<sup>2</sup>', '(7/4)<sup>2</sup>cn<sup>2</sup>'], ['343', 'c(n/8)<sup>2</sup>', '(7/4)<sup>3</sup>cn<sup>2</sup>'],
        ['7<sup>i</sup>', 'c(n/2<sup>i</sup>)<sup>2</sup>', '(7/4)<sup>i</sup>cn<sup>2</sup>'],
        ['n<sup>lg 7</sup>', 'Θ(1)', 'Θ(n<sup>lg 7</sup>)']],
      height: 'lg n', heightHtml: 'lg n', levels: 'lg n + 1',
      leavesSvg: '7^{lg n} = n^{lg 7} leaves', leavesHtml: '7<sup>lg n</sup> = n<sup>lg 7</sup>',
      sum: '(4/3)c(n<sup>lg 7</sup> − n<sup>2</sup>) + Θ(n<sup>lg 7</sup>)',
      verdict: 'Θ(n<sup>lg 7</sup>)',
      msgs: {
        root: 'Expand T(n): the root costs cn²; its 7 children are subproblems T(n/2).',
        d1: 'Depth 1: 7 nodes, each costing c(n/2)². Level total: 7c(n/2)² = (7/4)cn².',
        d2: 'Depth 2: 49 nodes of cost c(n/4)². Level total: (7/4)²cn², bigger than the level above.',
        d3: 'Depth i: 7<sup>i</sup> nodes of cost c(n/2<sup>i</sup>)², so level i costs (7/4)<sup>i</sup>cn²: the levels grow.',
        height: 'Sizes halve at each level and reach 1 at depth lg n: lg n + 1 levels.',
        leaves: 'The bottom level has 7<sup>lg n</sup> = n<sup>lg 7</sup> leaves, each Θ(1): Θ(n<sup>lg 7</sup>) in total.',
        sum: 'An increasing geometric series is within a constant factor of its last term: (7/4)<sup>lg n</sup>cn² = cn<sup>lg 7</sup>.',
        verdict: 'Increasing geometric series: the leaves dominate. T(n) = Θ(n<sup>lg 7</sup>) = O(n<sup>2.81</sup>).',
      },
    },
    unbal: {
      label: 'T(n) = T(n/3) + T(2n/3) + cn  (Figure 4.2)',
      a: 2, b: 0, kind: 'unbal', rec: 'T(n) = T(n/3) + T(2n/3) + cn',
      // node k at depth i: its size is 2^(number of right turns) n / 3^i
      cost: (i, k) => { if (!i) return 'cn'; const m = pw(2, popcount(k)); return `c(${m > 1 ? m : ''}n/${pw(3, i)})`; },
      sub: (i, k) => { if (!i) return 'T(n)'; const m = pw(2, popcount(k)); return `T(${m > 1 ? m : ''}n/${pw(3, i)})`; },
      rows: [['1', 'cn', 'cn'], ['2', 'c(n/3), c(2n/3)', 'cn'], ['4', 'c(n/9)…c(4n/9)', 'cn'],
        ['8', 'c(n/27)…c(8n/27)', 'cn'], ['≤ 2<sup>i</sup>', 'c(2<sup>j</sup>n/3<sup>i</sup>)', '≤ cn'],
        ['Θ(n)', 'Θ(1)', 'Θ(n)']],
      height: '', heightHtml: '⌊log<sub>3/2</sub>(n/n<sub>0</sub>)⌋ + 1', levels: '⌊log<sub>3/2</sub>(n/n<sub>0</sub>)⌋ + 1 = Θ(lg n)',
      leavesSvg: 'L(n) = L(n/3) + L(2n/3): Θ(n) leaves', leavesHtml: 'L(n) = Θ(n), not 2<sup>h</sup>',
      sum: '≤ cn · h + Θ(n) = O(n lg n)',
      verdict: 'O(n lg n)',
      msgs: {
        root: 'Expand T(n): the root costs cn; its children are T(n/3) (go left) and T(2n/3) (go right).',
        d1: 'Depth 1: costs c(n/3) and c(2n/3). Level total: cn.',
        d2: 'Depth 2: sizes n/9, 2n/9, 2n/9, 4n/9. Level total: cn again.',
        d3: 'Every full level costs cn. Lower levels are missing nodes, so they cost at most cn.',
        height: 'Leftmost path: n, n/3, … hits Θ(1) at depth log<sub>3</sub> n. Rightmost: n, 2n/3, … at depth log<sub>3/2</sub> n = Θ(lg n).',
        leaves: 'Leaves satisfy L(n) = L(n/3) + L(2n/3), so L(n) = Θ(n): far fewer than the 2<sup>h</sup> of a complete tree.',
        sum: 'Internal nodes: at most cn per level times Θ(lg n) levels. Leaves: Θ(n).',
        verdict: 'Levels cost (at most) the same: T(n) = O(n lg n); Exercise 4.4-3 shows Θ(n lg n). The master method does not apply.',
      },
    },
  };
  function popcount(k) { let c = 0; while (k) { c += k & 1; k >>= 1; } return c; }

  /* stage: 0 T(n) | 1..4 expanded depth 0..3 | 5 height | 6 leaves | 7 sum | 8 verdict */
  function rtreeFrames(P) {
    const F = [];
    F.push({ stage: 0, msg: `Part (a): the recursion tree for ${P.rec} starts as the single unexpanded term T(n).` });
    F.push({ stage: 1, msg: P.msgs.root });
    F.push({ stage: 2, msg: P.msgs.d1 });
    F.push({ stage: 3, msg: P.msgs.d2 });
    F.push({ stage: 4, msg: P.msgs.d3 });
    F.push({ stage: 5, msg: P.msgs.height });
    F.push({ stage: 6, msg: P.msgs.leaves });
    F.push({ stage: 7, msg: P.msgs.sum });
    F.push({ stage: 8, msg: P.msgs.verdict });
    F.forEach((f) => (f.msg = `<span>${f.msg}</span>`));
    return F;
  }

  const TW = 400, TH = 244, YS = [18, 64, 110, 156], YDOTS = 184, YLEAF = 208;
  const XL = 40, XR = TW - 34, CH = 6.3;   // tree spans [XL, XR]; CH = px per character
  function drawTree(host, P, f) {
    const svg = sv('svg', { viewBox: `0 0 ${TW} ${TH}`, preserveAspectRatio: 'xMidYMid meet' });
    const st = f.stage, a = P.a, span = XR - XL, final = st >= 8;
    const ink = 'var(--ink)', mut = 'var(--muted)';
    const deepest = Math.min(st - 1, DMAX);     // deepest expanded depth (-1: none)
    const levels = [];                          // {mode, xs, y, r}
    for (let d = 0; d <= Math.min(deepest + 1, DMAX); d++) {
      const k = pw(a, d), expanded = d <= deepest;
      const labels = Array.from({ length: k }, (_, j) => (expanded ? P.cost(d, j) : P.sub(d, j)));
      const wmax = Math.max(...labels.map((s) => s.length)) * CH + 10;
      const xs = Array.from({ length: k }, (_, j) => XL + (j + 0.5) * span / k);
      let mode = 'box';
      if (k * (wmax + 4) > span) mode = span / k >= 6 ? 'dot' : 'count';
      levels.push({ d, k, mode, xs, y: YS[d], labels, wmax, expanded, r: Math.max(2.2, Math.min(5, span / k / 2 - 1.2)) });
    }
    // highlight bands when every level costs the same
    if (final && (P.kind === 'equal' || P.kind === 'unbal')) {
      levels.forEach((L) => {
        svg.appendChild(sv('rect', { x: XL - 4, y: L.y - 13, width: XR - XL + 30, height: 26, rx: 5, style: 'fill:var(--highlight)' }));
        if (P.kind === 'equal') svg.appendChild(sv('text', { x: TW - 4, y: L.y + 4, 'text-anchor': 'end', style: 'font-size:11px;font-weight:700;fill:var(--accent)' }, 'cn'));
      });
    }
    // edges
    for (let t = 1; t < levels.length; t++) {
      const U = levels[t - 1], V = levels[t];
      if (U.mode === 'count' || V.mode === 'count') continue;
      const hu = U.mode === 'box' ? 10 : U.r, hv = V.mode === 'box' ? 10 : V.r;
      V.xs.forEach((x, j) => {
        const px = U.xs[Math.floor(j / a)];
        svg.appendChild(sv('line', { x1: px, y1: U.y + hu, x2: x, y2: V.y - hv, class: 'g-edge', style: `stroke-width:${V.mode === 'dot' && V.k > 9 ? 0.8 : 1.4}` }));
      });
    }
    // nodes
    levels.forEach((L) => {
      const fresh = L.expanded && L.d === deepest && st <= 4;
      const dom = final && P.kind === 'dec' && L.d === 0;
      const fill = dom ? 'var(--highlight)' : fresh ? 'var(--highlight)' : L.expanded ? 'var(--card)' : 'none';
      const stroke = dom ? 'var(--accent)' : fresh ? 'var(--warn)' : L.expanded ? ink : mut;
      const dash = L.expanded ? '' : 'stroke-dasharray:3 2;';
      if (L.mode === 'box') {
        L.xs.forEach((x, j) => {
          const w = L.labels[j].length * CH + 10;
          svg.appendChild(sv('rect', { x: x - w / 2, y: L.y - 10, width: w, height: 20, rx: 4,
            style: `fill:${fill};stroke:${stroke};stroke-width:${dom ? 2.5 : 1.4};${dash}` }));
          svg.appendChild(sv('text', { x, y: L.y + 4, 'text-anchor': 'middle',
            style: `font-family:ui-monospace,Menlo,Consolas,monospace;font-size:10.5px;font-weight:600;fill:${L.expanded ? ink : mut}` }, L.labels[j]));
        });
        if (dom) svg.appendChild(sv('text', { x: L.xs[0] + L.wmax / 2 + 8, y: L.y + 4, style: 'font-size:11px;font-weight:700;fill:var(--accent)' }, '← root dominates'));
      } else if (L.mode === 'dot') {
        const dfill = fresh ? 'var(--warn)' : L.expanded ? 'var(--accent2)' : 'none';
        L.xs.forEach((x) => svg.appendChild(sv('circle', { cx: x, cy: L.y, r: L.r, style: `fill:${dfill};stroke:${L.expanded ? (fresh ? 'var(--warn)' : 'var(--accent2)') : mut};stroke-width:1;${dash}` })));
      } else {
        svg.appendChild(sv('line', { x1: XL, y1: L.y, x2: XR, y2: L.y, style: `stroke:${L.expanded ? 'var(--accent2)' : mut};stroke-width:1;stroke-dasharray:2 3` }));
      }
      if (L.mode !== 'box') {
        const uni = L.labels.every((s) => s === L.labels[0]);
        const txt = uni ? `${L.k} nodes, each ${L.labels[0]}` : `${L.k} nodes: ${L.labels[0]} … ${L.labels[L.k - 1]}`;
        const ty = L.mode === 'dot' ? L.y + L.r + 11 : L.y + 4;
        const tw = txt.length * 6 + 10;
        svg.appendChild(sv('rect', { x: (XL + XR) / 2 - tw / 2, y: ty - 10, width: tw, height: 13, rx: 3, style: 'fill:var(--paper);opacity:.92' }));
        svg.appendChild(sv('text', { x: (XL + XR) / 2, y: ty, 'text-anchor': 'middle', style: `font-size:10.5px;font-weight:600;fill:${L.expanded ? 'var(--accent2)' : mut}` }, txt));
      }
    });
    // levels below depth 3, leaves, height
    if (st >= 5) {
      [0.2, 0.5, 0.8].forEach((t) => svg.appendChild(sv('text', { x: XL + t * span, y: YDOTS, 'text-anchor': 'middle', style: `font-size:15px;fill:${mut}` }, '⋮')));
      const leafDom = final && P.kind === 'inc';
      if (P.kind === 'unbal') {
        // leaves at different depths: shallow on the left, deep on the right
        const m = 9;
        for (let j = 0; j < m; j++) {
          const x = XL + 12 + j * (span - 24) / (m - 1), y = YLEAF - 12 + j * 2;
          svg.appendChild(sv('text', { x, y, 'text-anchor': 'middle', style: `font-size:10px;font-weight:600;fill:${st >= 6 ? ink : mut}` }, j === 4 ? '…' : 'Θ(1)'));
        }
      } else {
        if (leafDom) svg.appendChild(sv('rect', { x: XL - 4, y: YLEAF - 13, width: span + 8, height: 38, rx: 5, style: 'fill:var(--highlight);stroke:var(--accent);stroke-width:1.5' }));
        const m = 9;
        for (let j = 0; j < m; j++) {
          const x = XL + 12 + j * (span - 24) / (m - 1);
          svg.appendChild(sv('text', { x, y: YLEAF, 'text-anchor': 'middle', style: `font-size:10px;font-weight:600;fill:${st >= 6 ? ink : mut}` }, j === 4 ? '…' : 'Θ(1)'));
        }
      }
      if (st >= 6) {
        svg.appendChild(rich((XL + XR) / 2, YLEAF + 19, P.leavesSvg + (leafDom ? '  ← leaves dominate' : ''),
          { 'text-anchor': 'middle', style: `font-size:11px;font-weight:700;fill:${leafDom ? 'var(--accent)' : 'var(--accent2)'}` }));
      }
      // height arrow(s)
      const arrow = (x, y2, label, side) => {
        svg.appendChild(sv('line', { x1: x, y1: YS[0] - 8, x2: x, y2, style: 'stroke:var(--accent2);stroke-width:1.3' }));
        svg.appendChild(sv('path', { d: `M${x - 4},${YS[0] - 2} L${x},${YS[0] - 9} L${x + 4},${YS[0] - 2} Z M${x - 4},${y2 - 6} L${x},${y2 + 1} L${x + 4},${y2 - 6} Z`, style: 'fill:var(--accent2)' }));
        const my = (YS[0] + y2) / 2, tx = side < 0 ? x - 6 : x + 12;
        svg.appendChild(rich(tx, my, label, { 'text-anchor': 'middle', transform: `rotate(-90 ${tx} ${my})`, style: 'font-size:11px;font-weight:700;fill:var(--accent2)' }));
      };
      if (P.kind === 'unbal') {
        arrow(18, YLEAF - 12, 'log_{3} n', -1);
        arrow(TW - 22, YLEAF + 12, 'log_{3/2} n', 1);
      } else {
        arrow(18, YLEAF - 4, 'height ' + P.height, -1);
      }
    }
    host.replaceChildren(svg);
  }

  function rtreeTable(P, f) {
    const st = f.stage, final = st >= 8;
    const heads = ['0', '1', '2', '3', 'i', 'leaves'];
    const shown = (r) => (r <= 3 ? st >= r + 1 : r === 4 ? st >= 4 : st >= 6);
    const cur = (r) => (r <= 3 ? st === r + 1 : r === 4 ? st === 4 : st === 6);
    const dom = (r) => final && ((P.kind === 'dec' && r === 0) || (P.kind === 'inc' && r === 5) ||
      ((P.kind === 'equal' || P.kind === 'unbal') && r <= 4));
    const pad = 'padding:.16rem .3rem';
    let h = `<table class="tbl" style="font-size:.72em;margin:.1rem 0;width:100%"><tr><th style="${pad}">depth</th><th style="${pad}">nodes</th><th style="${pad}">cost per node</th><th style="${pad}">level cost</th></tr>`;
    P.rows.forEach((row, r) => {
      h += `<tr><th style="${pad}">${heads[r]}</th>`;
      row.forEach((v, c) => {
        const ok = shown(r);
        let cls = !ok ? 'empty' : cur(r) ? 'cur' : (dom(r) && c === 2) ? 'path' : '';
        h += `<td class="${cls}" style="${pad}">${ok ? v : '·'}</td>`;
      });
      h += '</tr>';
    });
    return h + '</table>';
  }

  A.panels['d02-rtree'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 320px' });
    const left = A.el('div', { class: 'panel' });
    const pick = A.el('select', { 'aria-label': 'recurrence' });
    Object.entries(RT).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const top = A.el('div', { class: 'controls', style: 'margin-top:0' });
    top.append(pick);
    const canvas = A.el('div', { class: 'gcanvas', style: 'margin-top:.4rem' });
    left.append(top, canvas);
    const side = A.el('div', { class: 'side' });
    const tcard = A.el('div', { class: 'card' });
    const scard = A.el('div', { class: 'card' });
    side.append(tcard, scard);
    lay.append(left, side);
    root.appendChild(lay);
    let P = RT.merge;
    const st = new A.Stepper(root, {
      delay: 1600,
      render: (f) => {
        drawTree(canvas, P, f);
        tcard.innerHTML = `<div class="title">Cost of each level</div>` + rtreeTable(P, f);
        const s = f.stage, line = (k, v, on) => `<div><b>${k}</b> ${on ? v : '<span style="color:var(--muted)">·</span>'}</div>`;
        scard.innerHTML = `<div class="title" style="display:flex;flex-wrap:wrap;gap:0 .4rem;justify-content:space-between;align-items:center">${A.esc(P.rec)}` +
          `${s >= 8 ? `<span class="pill ok" style="white-space:nowrap">T(n) = ${P.verdict}</span>` : '<span class="pill" style="white-space:nowrap">T(n) = ?</span>'}</div>` +
          line(P.kind === 'unbal' ? 'height:' : 'levels:', P.levels, s >= 5) + line('leaves:', P.leavesHtml, s >= 6) +
          line('total:', P.sum, s >= 7);
      },
    });
    pick.onchange = () => { P = RT[pick.value]; st.load(rtreeFrames(P)); };
    st.load(rtreeFrames(P));
  };

  /* ======================= Counting inversions ======================= */
  const MC_CODE = [
    'MERGE-COUNT(A, p, q, r)',
    '  nL = q - p + 1',
    '  nR = r - q',
    '  let L[0 : nL - 1] and R[0 : nR - 1] be new arrays',
    '  copy A[p : q] into L and A[q + 1 : r] into R',
    '  i = 0',
    '  j = 0',
    '  k = p',
    '  inv = 0',
    '  while i < nL and j < nR',
    '      if L[i] ≤ R[j]',
    '          A[k] = L[i]',
    '          i = i + 1',
    '      else A[k] = R[j]',
    '          inv = inv + (nL - i)  // added',
    '          j = j + 1',
    '      k = k + 1',
    '  copy the rest of L or R into A[k : r]',
    '  return inv',
  ];

  function bruteInversions(a) {
    const pairs = [];
    for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) if (a[i] > a[j]) pairs.push([i + 1, j + 1]);
    return pairs;
  }

  function invFrames(input, src) {
    const n = input.length, A0 = input.slice(), arr = input.slice(), F = [];
    const nodes = [];
    (function build(p, r, d) {
      const nd = { p, r, d, q: null, vals: arr.slice(p, r + 1), st: 'orig', inv: 0 };
      nodes.push(nd);
      if (p < r) { nd.q = Math.floor((p + r) / 2); build(p, nd.q, d + 1); build(nd.q + 1, r, d + 1); }
    })(0, n - 1, 0);
    const maxD = Math.max(...nodes.map((x) => x.d));
    let shownD = 0, total = 0;
    const snap = (o) => F.push(Object.assign({
      n, shownD, total, brute: null, line: undefined,
      groups: nodes.map((x) => ({ p: x.p, r: x.r, d: x.d, vals: x.vals.slice(), st: x.st, inv: x.inv })),
      mv: null, A: arr.slice(),
    }, o));
    const fmt = (xs) => xs.join(', ');
    snap({ msg: `${src ? `A = ⟨${fmt(input)}⟩, ${src}. ` : ''}Inversion: i &lt; j with A[i] &gt; A[j]. MERGE-COUNT = CLRS MERGE + lines 8, 14, 18; merge sort then counts in Θ(n lg n).` });
    for (let d = 1; d <= maxD; d++) {
      shownD = d;
      snap({ msg: d === 1
        ? `MERGE-SORT divides A[1 : ${n}] at q = ⌊(p + r)/2⌋ = ${Math.floor((1 + n) / 2)}, then recurses on each half.`
        : `Divide again (depth ${d}). One-element subarrays are sorted and contain 0 inversions.` });
    }
    // merges in the order MERGE-SORT performs them (postorder)
    const post = [];
    (function visit(k) {
      const nd = nodes[k];
      if (nd.p === nd.r) return;
      const li = nodes.indexOf(nodes.find((x, t) => t > k && x.p === nd.p && x.r === nd.q && x.d === nd.d + 1));
      const ri = nodes.indexOf(nodes.find((x, t) => t > k && x.p === nd.q + 1 && x.r === nd.r && x.d === nd.d + 1));
      visit(li); visit(ri); post.push(nd);
    })(0);
    post.forEach((nd) => {
      const { p, q, r } = nd, L = arr.slice(p, q + 1), R = arr.slice(q + 1, r + 1), nL = L.length, nR = R.length;
      const out = Array(r - p + 1).fill(null);
      let i = 0, j = 0, k = 0, inv = 0;
      nd.st = 'active';
      const P1 = p + 1, Q1 = q + 1, R1 = r + 1;
      const mv = (o) => Object.assign({ p, L: L.slice(), R: R.slice(), out: out.slice(), i, j, k, inv, nL, nR, cL: {}, cR: {}, cA: {} }, o);
      const filled = () => { const c = {}; for (let t = 0; t < k; t++) c[t] = 'sorted'; return c; };
      const used = (m) => { const c = {}; for (let t = 0; t < m; t++) c[t] = 'dim'; return c; };
      snap({ line: 4, mv: mv({ cL: used(0), cR: used(0) }),
        msg: `MERGE-COUNT(A, ${P1}, ${Q1}, ${R1}): nL = ${nL}, nR = ${nR}. Copy A[${P1} : ${Q1}] into L and A[${Q1 + 1} : ${R1}] into R; inv = 0.` });
      while (i < nL && j < nR) {
        snap({ line: [9, 10], mv: mv({ cL: Object.assign(used(i), { [i]: 'cmp' }), cR: Object.assign(used(j), { [j]: 'cmp' }), cA: filled() }),
          msg: `Compare L[${i}] = ${L[i]} with R[${j}] = ${R[j]}.` });
        if (L[i] <= R[j]) {
          out[k] = L[i];
          snap({ line: [11, 12], mv: mv({ cL: Object.assign(used(i), { [i]: 'move' }), cR: used(j), cA: Object.assign(filled(), { [k]: 'move' }) }),
            msg: `L[${i}] = ${L[i]} ≤ R[${j}] = ${R[j]}: copy L[${i}] into A[${P1 + k}]. No new inversion.` });
          i++;
        } else {
          out[k] = R[j];
          const add = nL - i, partners = L.slice(i);
          inv += add; total += add;
          const cL = used(i); for (let t = i; t < nL; t++) cL[t] = 'pivot';
          snap({ line: [13, 14], mv: mv({ cL, cR: Object.assign(used(j), { [j]: 'key' }), cA: Object.assign(filled(), { [k]: 'move' }), add }),
            msg: `R[${j}] = ${R[j]} &lt; L[${i}] = ${L[i]}: R[${j}] is smaller than the nL − i = ${nL} − ${i} = ${add} remaining element${add > 1 ? 's' : ''} of L (${fmt(partners)}), so inv += ${add}.` });
          j++;
        }
        k++;
      }
      if (k < out.length) {
        const fromL = i < nL, rest = fromL ? L.slice(i) : R.slice(j), k0 = k;
        rest.forEach((v) => { out[k++] = v; });
        const cA = {}; for (let t = 0; t < out.length; t++) cA[t] = t >= k0 ? 'move' : 'sorted';
        const mark = (m, from, len) => { const c = used(m); for (let t = from; t < len; t++) c[t] = 'move'; return c; };
        snap({ line: 17, mv: mv({ cL: fromL ? mark(i, i, nL) : used(nL), cR: fromL ? used(nR) : mark(j, j, nR), cA, i: fromL ? i : nL, j: fromL ? nR : j, k: k0 }),
          msg: fromL
            ? `R is used up: copy ${fmt(rest)} from L. Inversions with R were already counted.`
            : `L is used up: copy ${fmt(rest)} from R. They exceed every element of L: no inversions.` });
      }
      for (let t = 0; t < out.length; t++) arr[p + t] = out[t];
      nd.vals = out.slice(); nd.st = 'done'; nd.inv = inv;
      const cA = {}; for (let t = 0; t < out.length; t++) cA[t] = 'sorted';
      snap({ line: 18, mv: mv({ cL: used(nL), cR: used(nR), cA, i: nL, j: nR, k: out.length }),
        msg: `return inv = ${inv}. A[${P1} : ${R1}] is sorted; running total = ${total}.` });
    });
    const pairs = bruteInversions(A0);
    const list = pairs.length && pairs.length <= 7 ? `: ${pairs.map((x) => `(${x[0]}, ${x[1]})`).join(', ')}` : '';
    snap({ brute: pairs.length, done: true,
      msg: `Done: sum of all MERGE-COUNT results = ${total}. Brute force (Θ(n²), all ${n * (n - 1) / 2} pairs) finds ${pairs.length}${list}.` });
    F.forEach((f) => (f.msg = `<span>${f.msg}</span>`));
    return F;
  }

  function cells(vals, cls, tags, base, label) {
    const w = A.el('div', { class: 'arr', style: 'min-height:0;padding:0;justify-content:flex-start;gap:3px' });
    w.appendChild(A.el('div', { class: 'cell', style: 'justify-content:center;width:1.4em' },
      `<div class="tag"></div><div style="font-family:'JetBrains Mono',monospace;font-weight:700;color:var(--accent2);height:28px;line-height:28px">${label}</div><div class="idx">&nbsp;</div>`));
    vals.forEach((v, t) => {
      const c = A.el('div', { class: 'cell' });
      c.appendChild(A.el('div', { class: 'tag' }, (tags && tags[t]) || ''));
      const k = ['bar'];
      if (cls && cls[t]) k.push(cls[t]);
      if (v === null) k.push('hole');
      c.appendChild(A.el('div', { class: k.join(' '), style: 'height:28px;width:28px;align-items:center;padding-bottom:0' }, v === null ? '' : A.esc(v)));
      c.appendChild(A.el('div', { class: 'idx' }, String(t + base)));
      w.appendChild(c);
    });
    return w;
  }

  const INV_SETS = {
    clrs: { label: '2-4(a)', src: 'Problem 2-4(a)', a: [2, 3, 8, 6, 1] },
    fig24: { label: 'Fig. 2.4', src: 'Figure 2.4', a: [12, 3, 7, 9, 14, 6, 11, 2] },
  };

  A.panels['d02-inversions'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 360px' });
    const left = A.el('div', { class: 'panel' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Problem 2-4(a) / Figure 2.4' });
    Object.entries(INV_SETS).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const field = A.el('input', { type: 'text', value: INV_SETS.clrs.a.join(', '), size: '9', 'aria-label': 'input array' });
    const load = A.el('button', { class: 'btn reset', type: 'button' }, 'Load');
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, field, load, rnd);
    const tree = A.el('div', { style: 'margin:.4rem 0 .15rem' });
    const merge = A.el('div', { style: 'border-top:1px dashed var(--card-border);padding-top:.25rem' });
    const counts = A.el('div', { style: 'margin-top:.2rem' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.1rem' });
    keyBox.innerHTML = '<span><i style="background:#f5b7b1"></i>compare</span><span><i style="background:#f9e79f"></i>R[j] copied</span><span><i style="background:#d2b4de"></i>new inversions</span><span><i style="background:#aed6f1"></i>placed</span>';
    left.append(inp, tree, merge, counts, keyBox);
    const side = A.el('div', { class: 'side' });
    const code = A.el('div', { style: 'font-size:.9em' });
    side.append(code);
    lay.append(left, side);
    root.appendChild(lay);
    let maxD = 1;
    const st = new A.Stepper(root, {
      delay: 1300,
      render: (f) => {
        // recursion (split) tree: one row per depth, groups placed by index range
        let h = '';
        for (let d = 0; d <= maxD; d++) {
          h += '<div style="position:relative;height:20px">';
          f.groups.filter((g) => g.d === d && d <= f.shownD).forEach((g) => {
            const cls = g.st === 'active' ? 'pill on' : g.st === 'done' ? 'pill ok' : 'pill';
            const extra = g.st === 'done' && g.p !== g.r ? `<b style="color:var(--accent)"> +${g.inv}</b>` : '';
            h += `<span class="${cls}" style="position:absolute;left:calc(${100 * g.p / f.n}% + 1px);width:calc(${100 * (g.r - g.p + 1) / f.n}% - 2px);margin:0;text-align:center;white-space:nowrap;overflow:hidden;box-sizing:border-box;padding:.05rem .1rem">${g.vals.join(' ')}${extra}</span>`;
          });
          h += '</div>';
        }
        tree.innerHTML = h;
        const m = f.mv;
        const row1 = A.el('div', { style: 'display:flex;gap:.8rem;min-height:56px;align-items:flex-end' });
        const row2 = A.el('div', { style: 'display:flex;min-height:56px;align-items:flex-end' });
        if (m) {
          row1.append(cells(m.L, m.cL, m.i < m.nL ? { [m.i]: 'i' } : {}, 0, 'L'), cells(m.R, m.cR, m.j < m.nR ? { [m.j]: 'j' } : {}, 0, 'R'));
          row2.append(cells(m.out, m.cA, m.k < m.out.length ? { [m.k]: 'k' } : {}, m.p + 1, 'A'));
        } else {
          row1.appendChild(A.el('div', { style: 'color:var(--muted);font-size:.8em;align-self:center' }, 'L and R appear during each call of MERGE-COUNT.'));
          const c = {}; if (f.done) f.A.forEach((_, t) => (c[t] = 'sorted'));
          row2.append(cells(f.A, c, {}, 1, 'A'));
        }
        merge.replaceChildren(row1, row2);
        const inv = m ? m.inv : 0;
        counts.innerHTML = `<span class="pill${m && m.add ? ' on' : ''}" title="inversions found by this call of MERGE-COUNT">inv = ${m ? inv : '–'}</span>` +
          `<span class="pill${m && m.add ? ' on' : ''}" title="running total over all merges">total = ${f.total}</span>` +
          `<span class="pill${f.brute !== null ? ' ok' : ''}" title="two nested loops over all pairs">brute force: ${f.brute === null ? '?' : f.brute + (f.brute === f.total ? ' ✓' : ' ✗')}</span>`;
        A.codeView(code, MC_CODE, f.line);
      },
    });
    const parse = () => field.value.split(/[\s,]+/).filter(Boolean).map(Number).filter((x) => !Number.isNaN(x)).slice(0, 8);
    const run = (v, src) => { maxD = Math.ceil(Math.log2(Math.max(v.length, 1))); st.load(invFrames(v, src)); };
    load.onclick = () => { const v = parse(); if (v.length) { pick.selectedIndex = -1; run(v); } };
    pick.onchange = () => { const S = INV_SETS[pick.value]; field.value = S.a.join(', '); run(S.a, S.src); };
    rnd.onclick = () => {
      const v = Array.from({ length: 8 }, (_, t) => t + 1);
      for (let t = v.length - 1; t > 0; t--) { const s = Math.floor(Math.random() * (t + 1)); [v[t], v[s]] = [v[s], v[t]]; }
      field.value = v.join(', '); pick.selectedIndex = -1; run(v);
    };
    run(INV_SETS.clrs.a, INV_SETS.clrs.src);
  };
})();
