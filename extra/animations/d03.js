/* D03 Sorting and selection:
   PARTITION (Lomuto) with the four regions of its loop invariant (CLRS 7.1,
   Figures 7.1 and 7.2); BUILD-MAX-HEAP and HEAPSORT on the array of
   Figures 6.3 and 6.4 (CLRS 6.3-6.4); COUNTING-SORT on Figure 8.2 (CLRS 8.2).
   Arrays are 1-indexed as in the pseudocode (index 0 unused, except C[0 : k]). */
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

  /* One row of fixed-height boxes.
     items: [{v (html), cls, style, tag, idx, ghost}] or {sep: true} for a divider. */
  function strip(label, items, o) {
    o = o || {};
    const w = o.w || 30, h = o.h || 28, gap = o.gap === undefined ? 3 : o.gap;
    const box = A.el('div', { class: 'arr', style: `min-height:0;padding:0;gap:${gap}px;justify-content:${o.center ? 'center' : 'flex-start'}` });
    if (label) box.appendChild(A.el('div', { class: 'cell', style: 'width:1.3em' },
      `<div class="tag"></div><div style="${MONO};font-weight:700;color:var(--accent2);height:${h}px;line-height:${h}px">${label}</div><div class="idx">&nbsp;</div>`));
    items.forEach((it) => {
      if (it.sep) {
        box.appendChild(A.el('div', { class: 'cell', title: it.title || '' },
          `<div class="tag"></div><div style="width:3px;height:${h + 6}px;margin-top:-3px;background:var(--accent);border-radius:2px"></div><div class="idx">&nbsp;</div>`));
        return;
      }
      const c = A.el('div', { class: 'cell' });
      c.appendChild(A.el('div', { class: 'tag' }, it.tag || ''));
      const k = ['bar'];
      if (it.cls) k.push(...it.cls.split(' '));
      const empty = it.v === null || it.v === undefined;
      if (empty && !it.ghost) k.push('hole');
      c.appendChild(A.el('div', { class: k.join(' '),
        style: `height:${h}px;width:${w}px;align-items:center;padding-bottom:0;border-radius:4px;${it.ghost ? 'visibility:hidden;' : ''}${it.style || ''}` },
        empty ? '' : String(it.v)));
      c.appendChild(A.el('div', { class: 'idx' }, it.idx === undefined || it.idx === '' ? '&nbsp;' : String(it.idx)));
      box.appendChild(c);
    });
    return box;
  }
  const rng = (s, e) => (s > e ? 'empty' : s === e ? `A[${s}]` : `A[${s} : ${e}]`);
  const shuffle = (v) => { for (let t = v.length - 1; t > 0; t--) { const s = Math.floor(Math.random() * (t + 1)); [v[t], v[s]] = [v[s], v[t]]; } return v; };
  const distinct = (n, hi) => shuffle(Array.from({ length: hi }, (_, t) => t + 1)).slice(0, n);
  const parseNums = (s, max) => s.split(/[\s,]+/).filter(Boolean).map(Number).filter((x) => Number.isInteger(x)).slice(0, max);

  /* ======================= PARTITION (CLRS 7.1) ======================= */
  const PART_CODE = [
    'PARTITION(A, p, r)',
    '  x = A[r]                        // the pivot',
    '  i = p - 1                       // highest index into the low side',
    '  for j = p to r - 1              // process each element other than the pivot',
    '      if A[j] ≤ x                 // does this element belong on the low side?',
    '          i = i + 1               // index of a new slot in the low side',
    '          exchange A[i] with A[j] // put this element there',
    '  exchange A[i + 1] with A[r]     // pivot goes just to the right of the low side',
    '  return i + 1                    // new index of the pivot',
  ];
  // Figure 7.2 colours: tan (A[p : i] ≤ x), blue (A[i+1 : j-1] > x), white (A[j : r-1]), yellow (A[r] = x)
  const REG = {
    low: { style: 'background:var(--card-border);border-color:var(--muted);', label: '≤ x' },
    high: { cls: 'move', label: '> x' },
    unk: { style: 'background:var(--card);', label: 'unknown' },
    piv: { cls: 'key', label: 'x' },
  };
  const MARK = { cmp: 'box-shadow:0 0 0 3px var(--accent);', swap: 'box-shadow:0 0 0 3px var(--accent2);' };

  function partitionFrames(input, fig) {
    const n = input.length, a = [null].concat(input), p = 1, r = n, F = [];
    let i = null, j = null, lo = 0, hi = 0, piv = null, x = null;
    const L = 'abcdefghi';
    const snap = (line, msg, o) => F.push(Object.assign({ a: a.slice(), n, i, j, lo, hi, piv, x, line, msg, mark: {}, q: null }, o || {}));
    const figTag = (t) => (fig ? ` (Fig. 7.1(${t}))` : '');
    snap(0, `PARTITION(A, ${p}, ${r}) on ${fig ? 'the array of Figure 7.1' : `A = ⟨${input.join(', ')}⟩`}: rearrange A[${p} : ${r}] in place around a pivot.`);
    x = a[r]; piv = r;
    snap(1, `x = A[r] = A[${r}] = ${x} is the pivot (yellow).`);
    i = p - 1;
    snap(2, `i = p - 1 = ${i}: the low side A[p : i] is still empty.`);
    for (j = p; j <= r - 1; j++) {
      lo = i; hi = j - 1;
      snap(3, `j = ${j}. Invariant: ≤ x: ${rng(p, i)}; > x: ${rng(i + 1, j - 1)}; unknown: ${rng(j, r - 1)}.${figTag(L[j - p])}`);
      const tag = '';
      if (a[j] <= x) {
        snap(4, `A[${j}] = ${a[j]} ≤ x = ${x}: this element belongs on the low side.`, { mark: { [j]: 'cmp' } });
        i++;
        snap(5, `i = i + 1 = ${i}: index of a new slot in the low side${i === j ? ' (i = j)' : `, now held by ${a[i]} > x`}.`, { i, lo: i - 1, mark: { [j]: 'cmp' } });
        [a[i], a[j]] = [a[j], a[i]];
        lo = i; hi = j;
        snap(6, i === j
          ? `exchange A[${i}] with A[${j}]: ${a[i]} is “swapped with itself” and joins the low side.${tag}`
          : `exchange A[${i}] with A[${j}]: ${a[i]} joins the low side, ${a[j]} goes to the end of the high side.${tag}`,
        { i, lo, hi, mark: { [i]: 'swap', [j]: 'swap' } });
      } else {
        lo = i; hi = j;
        snap(4, `A[${j}] = ${a[j]} > x = ${x}: nothing to move; the high side grows to include it.${tag}`, { lo, hi, mark: { [j]: 'cmp' } });
      }
    }
    lo = i; hi = r - 1;
    snap(3, `j = ${r} = r: the loop ends after r - p = ${r - p} iterations; nothing is left unexamined.${figTag(L[r - p])}`, { j: r, lo, hi });
    const q = i + 1;
    [a[q], a[r]] = [a[r], a[q]];
    snap(7, `exchange A[${q}] with A[${r}]: the pivot goes just to the right of the low side.${figTag('i')}`,
      { j: null, piv: q, lo: i, hi: r, mark: { [q]: 'swap', [r]: 'swap' } });
    snap(8, `return q = i + 1 = ${q}: ${q > p ? rng(p, q - 1) + ' ≤ ' : ''}${x} = A[${q}]${q < r ? ' < ' + rng(q + 1, r) : ''}; the pivot is in its final place.`,
      { j: null, piv: q, lo: i, hi: r, q });
    F.forEach((f) => (f.msg = `<span>${f.msg}</span>`));
    return F;
  }

  function regionOf(f, k) {
    if (f.piv === k) return 'piv';
    if (k <= f.lo) return 'low';
    if (k <= f.hi) return 'high';
    return 'unk';
  }

  A.panels['d03-partition'] = function (root) {
    const panel = A.el('div', { class: 'panel', style: 'padding:.4rem .7rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 7.1 or a random array of 8 to 10 distinct values', style: 'max-width:8.2em' });
    pick.append(A.el('option', { value: 'fig71' }, 'Fig. 7.1'), A.el('option', { value: 'rand' }, 'random'));
    const field = A.el('input', { type: 'text', value: '2, 8, 7, 1, 3, 5, 6, 4', size: '18', 'aria-label': 'input array' });
    const load = A.el('button', { class: 'btn reset', type: 'button' }, 'Load');
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const vars = A.el('span', { style: 'margin-left:auto;white-space:nowrap' });
    inp.append(pick, A.el('span', { class: 'counter' }, 'A ='), field, load, rnd, vars);
    const arr = A.el('div', { style: 'margin-top:.35rem' });
    const info = A.el('div', { class: 'legend', style: 'justify-content:center;align-items:center;margin-top:.15rem' });
    panel.append(inp, arr, info);
    const code = A.el('div', { style: 'margin-top:.45rem;font-size:.94em' });
    root.append(panel, code);
    const W = 40, GAP = 4;
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const items = [{ v: null, ghost: true, tag: f.i === 0 ? 'i' : '', idx: '' }];
        for (let k = 1; k <= f.n; k++) {
          const t = [];
          if (k === 1) t.push('p');
          if (f.i === k) t.push('i');
          if (f.j === k) t.push('j');
          if (f.q === k) t.push('q');
          if (k === f.n) t.push('r');
          const R = REG[regionOf(f, k)];
          items.push({ v: f.a[k], idx: k, tag: t.join(','), cls: R.cls, style: (R.style || '') + (MARK[f.mark[k]] || '') });
        }
        const row = strip('', items, { w: W, h: 32, gap: GAP, center: true });
        // Figure 7.2-style brackets under the array: one segment per non-empty region
        const segs = A.el('div', { style: `display:flex;justify-content:center;gap:${GAP}px;margin-top:2px;${MONO};font-size:.7em;font-weight:700` });
        segs.appendChild(A.el('div', { style: `width:${W}px` }));
        let k = 1;
        while (k <= f.n) {
          const reg = regionOf(f, k);
          let e = k;
          while (e + 1 <= f.n && regionOf(f, e + 1) === reg) e++;
          const cnt = e - k + 1, R = REG[reg];
          const col = reg === 'low' ? 'var(--muted)' : reg === 'high' ? '#2874a6' : reg === 'piv' ? '#d4ac0d' : '#aab2b9';
          const lab = f.x === null ? '&nbsp;' : R.label;
          segs.appendChild(A.el('div', { style: `width:${cnt * W + (cnt - 1) * GAP}px;border-top:3px solid ${col};text-align:center;color:var(--ink);white-space:nowrap;overflow:hidden` }, lab));
          k = e + 1;
        }
        arr.replaceChildren(row, segs);
        const pill = (s, on) => `<span class="pill${on ? ' on' : ''}">${s}</span>`;
        info.innerHTML =
          `<span><i style="background:var(--card-border);border-color:var(--muted)"></i>A[p : i] ≤ x</span>` +
          `<span><i style="background:#aed6f1;border-color:#2874a6"></i>A[i+1 : j-1] &gt; x</span>` +
          `<span><i style="background:var(--card)"></i>A[j : r-1] unknown</span>` +
          `<span><i style="background:#f9e79f;border-color:#d4ac0d"></i>A[r] = x</span>` +
          `<span><i style="background:var(--card);box-shadow:0 0 0 2px var(--accent)"></i>compare</span>` +
          `<span><i style="background:var(--card);box-shadow:0 0 0 2px var(--accent2)"></i>exchange</span>`;
        vars.innerHTML = pill(`x = ${f.x === null ? '?' : f.x}`) + pill(`i = ${f.i === null ? '?' : f.i}`, f.line === 5) +
          pill(`j = ${f.j === null ? '–' : f.j}`, f.line === 3) + (f.q ? pill(`q = ${f.q}`, true) : '');
        A.codeView(code, PART_CODE, f.line);
      },
    });
    const run = (v, fig) => { field.value = v.join(', '); st.load(partitionFrames(v, fig)); };
    const randomArr = () => distinct(8 + Math.floor(Math.random() * 3), 30);
    pick.onchange = () => (pick.value === 'fig71' ? run([2, 8, 7, 1, 3, 5, 6, 4], true) : run(randomArr(), false));
    rnd.onclick = () => { pick.value = 'rand'; run(randomArr(), false); };
    load.onclick = () => {
      const v = parseNums(field.value, 12);
      if (!v.length) return;
      const fig = v.join(',') === '2,8,7,1,3,5,6,4';
      pick.value = fig ? 'fig71' : 'rand';
      run(v, fig);
    };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run([2, 8, 7, 1, 3, 5, 6, 4], true);
  };

  /* ======================= Heapsort (CLRS 6.2-6.4) ======================= */
  const HEAPIFY_CODE = [
    'MAX-HEAPIFY(A, i)',
    '  l = LEFT(i)',
    '  r = RIGHT(i)',
    '  if l ≤ A.heap-size and A[l] > A[i]',
    '      largest = l',
    '  else largest = i',
    '  if r ≤ A.heap-size and A[r] > A[largest]',
    '      largest = r',
    '  if largest ≠ i',
    '      exchange A[i] with A[largest]',
    '      MAX-HEAPIFY(A, largest)',
  ];
  const BUILD_CODE = [
    'BUILD-MAX-HEAP(A, n)',
    '  A.heap-size = n',
    '  for i = ⌊n/2⌋ downto 1',
    '      MAX-HEAPIFY(A, i)',
  ];
  const HEAPSORT_CODE = [
    'HEAPSORT(A, n)',
    '  BUILD-MAX-HEAP(A, n)',
    '  for i = n downto 2',
    '      exchange A[1] with A[i]',
    '      A.heap-size = A.heap-size - 1',
    '      MAX-HEAPIFY(A, 1)',
  ];

  function heapFrames(input, fig) {
    const n = input.length, a = [null].concat(input), F = [];
    let hs = null, phase = 'start', cl = 0, loopI = null;
    const stack = [];
    const snap = (hl, msg, o) => F.push(Object.assign({ a: a.slice(), n, hs, phase, cl, loopI, stack: stack.slice(), hl, msg, role: {}, mark: {} }, o || {}));
    const tail = (s) => { F[F.length - 1].msg += s; };

    function heapify(i) {
      stack.push(i);
      const l = 2 * i, r = 2 * i + 1;
      const role = { [i]: 'i' };
      if (l <= hs) role[l] = 'l';
      if (r <= hs) role[r] = 'r';
      if (l > hs) {
        snap([3, 5], `MAX-HEAPIFY(A, ${i}): l = ${l} > heap-size = ${hs}, so node ${i} has no child in the heap; largest = i, return.`,
          { role, mark: { [i]: 'cur' } });
        stack.pop();
        return;
      }
      snap([1, 2], `MAX-HEAPIFY(A, ${i}): l = LEFT(${i}) = ${l}, r = RIGHT(${i}) = ${r}${r > hs ? ` > heap-size = ${hs}` : ''}.`,
        { role, mark: { [i]: 'cur' } });
      let largest;
      const cmpMark = (lg, withR) => {
        const m = { [i]: 'cur', [l]: 'cmp' };
        if (withR && r <= hs) m[r] = 'cmp';
        m[lg] = 'lg';
        return m;
      };
      if (a[l] > a[i]) {
        largest = l;
        snap([3, 4], `A[l] = A[${l}] = ${a[l]} > A[i] = A[${i}] = ${a[i]}, so largest = l = ${l}.`, { role, mark: cmpMark(largest, false), largest });
      } else {
        largest = i;
        snap([3, 5], `A[l] = A[${l}] = ${a[l]} ≤ A[i] = A[${i}] = ${a[i]}, so largest = i = ${i}.`, { role, mark: cmpMark(largest, false), largest });
      }
      if (r <= hs) {
        if (a[r] > a[largest]) {
          const old = largest;
          largest = r;
          snap([6, 7], `A[r] = A[${r}] = ${a[r]} > A[largest] = A[${old}] = ${a[old]}, so largest = r = ${r}.`, { role, mark: cmpMark(largest, true), largest });
        } else {
          snap(6, `A[r] = A[${r}] = ${a[r]} ≤ A[largest] = A[${largest}] = ${a[largest]}: largest stays ${largest}.`, { role, mark: cmpMark(largest, true), largest });
        }
      } else {
        snap(6, `r = ${r} > heap-size = ${hs}: no right child, largest stays ${largest}.`, { role, mark: cmpMark(largest, false), largest });
      }
      if (largest !== i) {
        [a[i], a[largest]] = [a[largest], a[i]];
        snap([8, 9], `largest = ${largest} ≠ i: exchange A[${i}] with A[${largest}]; ${a[i]} moves up, ${a[largest]} sifts down to node ${largest}.`,
          { role: { [i]: 'i', [largest]: 'largest' }, mark: { [i]: 'swap', [largest]: 'swap' } });
        snap(10, `Recursive call MAX-HEAPIFY(A, largest) = MAX-HEAPIFY(A, ${largest}): the subtree at ${largest} may now violate the max-heap property.`,
          { mark: { [largest]: 'cur' } });
        heapify(largest);
      } else {
        snap(8, `largest = i: A[${i}] = ${a[i]} is at least as large as its children; the subtree at ${i} is a max-heap. Return.`,
          { role: { [i]: 'i' }, mark: { [i]: 'cur' } });
      }
      stack.pop();
    }

    snap(null, `HEAPSORT(A, ${n}) on ${fig ? 'the array of Figure 6.3' : `A = ⟨${input.join(', ')}⟩`}. Line 1 first calls BUILD-MAX-HEAP(A, ${n}).`, { cl: 1 });
    phase = 'build'; hs = n; cl = 1;
    const h = Math.floor(n / 2);
    snap(null, `BUILD-MAX-HEAP: A.heap-size = n = ${n}. Nodes ${h + 1} to ${n} are leaves, each a max-heap of size 1.`);
    for (let i = h; i >= 1; i--) {
      loopI = i; cl = 2;
      snap(null, `for loop: i = ${i}${i === h ? ' = ⌊n/2⌋' : ''}. Nodes ${i + 1} to ${n} are roots of max-heaps.${fig && n === 10 ? ` (Fig. 6.3(${'abcde'[h - i]}))` : ''}`,
        { mark: { [i]: 'cur' } });
      cl = 3;
      heapify(i);
    }
    loopI = null; cl = 2;
    snap(null, `BUILD-MAX-HEAP is done: A[1 : ${n}] = ⟨${a.slice(1).join(', ')}⟩ is a max-heap.${fig ? ' (Fig. 6.3(f))' : ''}`);
    phase = 'sort'; cl = 1;
    snap(null, `Back in HEAPSORT: the maximum ${a[1]} is at the root A[1].${fig ? ' (Fig. 6.4(a))' : ''}`);
    for (let i = n; i >= 2; i--) {
      loopI = i; cl = [2, 3];
      [a[1], a[i]] = [a[i], a[1]];
      snap(null, `i = ${i}: exchange A[1] with A[${i}]; the maximum ${a[i]} goes to its final position ${i}.`, { mark: { 1: 'swap', [i]: 'swap' } });
      hs--; cl = 4;
      snap(null, `A.heap-size = ${hs}: node ${i} leaves the heap; A[${i} : ${n}] holds the ${n - i + 1} largest values, sorted.`);
      cl = 5;
      heapify(1);
      if (fig && n === 10) tail(` (Fig. 6.4(${'bcdefghij'[n - i]}))`);
    }
    loopI = null; cl = 2; phase = 'done';
    snap(null, `The loop ends at i = 1: A = ⟨${a.slice(1).join(', ')}⟩ is sorted.${fig ? ' (Fig. 6.4(k))' : ''}`);
    F.forEach((f) => (f.msg = `<span>${f.msg}</span>`));
    return F;
  }

  const HM = { cur: 'cur', cmp: 'bad', lg: 'src', swap: 'done' };          // tree node classes
  const HB = { cur: { style: 'background:var(--warn);border-color:var(--warn);color:#fff;' }, cmp: { cls: 'cmp' },
    lg: { cls: 'pivot' }, swap: { cls: 'move' } };                         // array box classes
  const inHeap = (f, k) => f.phase !== 'done' && (f.hs === null || k <= f.hs);

  function heapTree(host, f) {
    const W = 360, H = 176, R = 15, n = f.n;
    const depth = Math.floor(Math.log2(n));
    const pos = (k) => {
      const d = Math.floor(Math.log2(k)), w = W / Math.pow(2, d);
      return { x: (k - Math.pow(2, d) + 0.5) * w, y: 30 + d * (depth >= 3 ? 37 : 50), d, w };
    };
    const svg = sv('svg', { viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'xMidYMid meet' });
    for (let k = 2; k <= n; k++) {
      const a = pos(Math.floor(k / 2)), b = pos(k), par = Math.floor(k / 2);
      const dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy);
      let cls = 'g-edge';
      if (!inHeap(f, k)) cls += ' faint';
      else if (f.mark[par] === 'swap' && f.mark[k] === 'swap') cls += ' path';
      else if (f.mark[par] === 'cur' && (f.mark[k] === 'cmp' || f.mark[k] === 'lg')) cls += ' active';
      else if (f.mark[par] === 'lg' && f.mark[k] === 'cmp') cls += ' active';
      svg.appendChild(sv('path', { d: `M${a.x + dx / L * R},${a.y + dy / L * R} L${b.x - dx / L * R},${b.y - dy / L * R}`, class: cls }));
    }
    for (let k = 1; k <= n; k++) {
      const p = pos(k);
      const cls = HM[f.mark[k]] || (inHeap(f, k) ? '' : 'ok');
      const g = sv('g', { class: ('g-node ' + cls).trim(), transform: `translate(${p.x},${p.y})` });
      g.appendChild(sv('circle', { r: R }));
      g.appendChild(sv('text', { class: 'key' }, String(f.a[k])));
      g.appendChild(sv('text', { x: -(R + 2), y: -(R - 3), style: `${MONO};font-size:10px;font-weight:600;fill:var(--muted);text-anchor:end` }, String(k)));
      let role = f.role[k];
      if (f.largest === k && role !== 'i') role = 'largest';   // largest = i: node i just turns purple
      if (role) {   // above the node; below it on the crowded bottom level; kept inside the viewBox
        const below = p.w < 60, half = role.length * 3.4 + 2;
        const away = below || k === 1 ? 0 : (k % 2 ? 10 : -10);   // away from the edge to the parent
        const lx = Math.min(Math.max(p.x + away, half), W - half) - p.x;
        g.appendChild(sv('text', { class: 'meta', x: lx, y: below ? R + 10 : -(R + 9) }, role));
      }
      svg.appendChild(g);
    }
    // corner notes: heap-size and the caller's loop index (top left), the MAX-HEAPIFY calls in progress (top right)
    const note = (x, y, t, anchor, col) => svg.appendChild(sv('text', { x, y,
      style: `${MONO};font-size:11px;font-weight:700;fill:${col};text-anchor:${anchor}` }, t));
    note(4, 13, `A.heap-size = ${f.hs === null ? '–' : f.hs}`, 'start', 'var(--accent2)');
    if (f.loopI !== null) note(4, 28, `${f.phase === 'build' ? 'BUILD-MAX-HEAP' : 'HEAPSORT'}: i = ${f.loopI}`, 'start', 'var(--muted)');
    if (f.stack.length) {
      note(W - 4, 13, 'MAX-HEAPIFY on', 'end', 'var(--muted)');
      note(W - 4, 28, f.stack.join(' → '), 'end', 'var(--accent)');
    }
    host.replaceChildren(svg);
  }

  const HEAP_SETS = {
    fig63: { label: 'Fig. 6.3', a: [4, 1, 3, 2, 16, 9, 10, 14, 8, 7] },
  };

  A.panels['d03-heapify'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 350px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.45rem .6rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figures 6.3 and 6.4' });
    Object.entries(HEAP_SETS).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, rnd);
    const tree = A.el('div', { class: 'gcanvas', style: 'margin-top:.3rem;background:transparent;border:0' });
    const arr = A.el('div', { style: 'margin-top:.1rem' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.25rem;gap:.45rem' });
    keyBox.innerHTML = '<span><i style="background:var(--warn)"></i>i</span><span><i style="background:#f5b7b1"></i>l, r</span>' +
      '<span><i style="background:#9b59b6"></i>largest</span><span><i style="background:#5dade2"></i>exchanged</span><span><i style="background:#82e0aa"></i>sorted, out of heap</span>';
    left.append(inp, tree, arr, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.45rem;font-size:.95em' });
    const caller = A.el('div', { style: 'min-height:7.7em' });
    const callee = A.el('div');
    side.append(caller, callee);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        heapTree(tree, f);
        const items = [];
        for (let k = 1; k <= f.n; k++) {
          const B = HB[f.mark[k]] || (inHeap(f, k) ? {} : { cls: 'sorted' });
          items.push({ v: f.a[k], idx: k, tag: f.role[k] && f.role[k].length === 1 ? f.role[k] : '', cls: B.cls, style: B.style });
          if (f.hs !== null && k === f.hs && k < f.n && f.phase !== 'done') items.push({ sep: true, title: 'heap-size boundary' });
        }
        arr.replaceChildren(strip('A', items, { w: 27, h: 26, gap: 3 }));
        A.codeView(caller, f.phase === 'build' ? BUILD_CODE : HEAPSORT_CODE, f.cl === null ? undefined : f.cl);
        A.codeView(callee, HEAPIFY_CODE, f.hl === null ? undefined : f.hl);
        callee.style.opacity = f.stack.length ? '1' : '.55';
      },
    });
    const run = (v, fig) => st.load(heapFrames(v, fig));
    pick.onchange = () => run(HEAP_SETS[pick.value].a, true);
    rnd.onclick = () => { pick.selectedIndex = -1; run(distinct(10, 30), false); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(HEAP_SETS.fig63.a, true);
  };

  /* ======================= COUNTING-SORT (CLRS 8.2) ======================= */
  const CS_CODE = [
    'COUNTING-SORT(A, n, k)',
    '  let B[1 : n] and C[0 : k] be new arrays',
    '  for i = 0 to k',
    '      C[i] = 0',
    '  for j = 1 to n',
    '      C[A[j]] = C[A[j]] + 1',
    '  // C[i] now contains the number of elements equal to i.',
    '  for i = 1 to k',
    '      C[i] = C[i] + C[i - 1]',
    '  // C[i] now contains the number of elements less than or equal to i.',
    '  // Copy A to B, starting from the end of A.',
    '  for j = n downto 1',
    '      B[C[A[j]]] = A[j]',
    '      C[A[j]] = C[A[j]] - 1 // to handle duplicate values',
    '  return B',
  ];

  function countingFrames(input, k, fig) {
    const n = input.length, A0 = [null].concat(input), F = [];
    let C = null, B = null, phase = '';
    const snap = (line, msg, o) => F.push(Object.assign({ n, k, A: A0, C: C && C.slice(), B: B && B.slice(), line, msg, phase, mA: {}, mC: {}, mB: {}, tA: {}, tC: {} }, o || {}));
    const sub = (v, j) => `${v}<sub style="line-height:0">${j}</sub>`;
    snap(0, `COUNTING-SORT(A, ${n}, ${k}) on ${fig ? 'the array of Figure 8.2' : `A = ⟨${input.join(', ')}⟩`}. Subscripts record each element's original position j.`);
    B = Array(n + 1).fill(null); C = Array(k + 1).fill(null);
    snap(1, `New arrays B[1 : ${n}] (output) and C[0 : ${k}] (working storage, one counter per key value).`);
    C.fill(0); phase = 'count';
    snap([2, 3], `C[i] = 0 for i = 0, 1, ..., ${k}.`);
    for (let j = 1; j <= n; j++) {
      C[A0[j]]++;
      snap([4, 5], `j = ${j}: A[${j}] = ${A0[j]}, so C[${A0[j]}] = ${C[A0[j]] - 1} + 1 = ${C[A0[j]]}.`, { mA: { [j]: 'key' }, mC: { [A0[j]]: 'cmp' }, tA: { [j]: 'j' } });
    }
    snap(6, `C[i] = number of elements equal to i: C = ⟨${C.join(', ')}⟩.${fig ? ' (Fig. 8.2(a))' : ''}`);
    phase = 'prefix';
    for (let i = 1; i <= k; i++) {
      const old = C[i];
      C[i] += C[i - 1];
      snap([7, 8], `i = ${i}: C[${i}] = C[${i}] + C[${i - 1}] = ${old} + ${C[i - 1]} = ${C[i]}.`, { mC: { [i]: 'key', [i - 1]: 'cmp' }, tC: { [i]: 'i' } });
    }
    snap(9, `C[i] = number of elements ≤ i: C = ⟨${C.join(', ')}⟩. C[v] is the last slot in B for key v.${fig ? ' (Fig. 8.2(b))' : ''}`);
    phase = 'place';
    snap(10, `Copy A to B from right to left: of several equal keys, the rightmost is placed first, in the rightmost free slot for that key.`);
    const figL = 'cde';
    for (let j = n; j >= 1; j--) {
      const v = A0[j], pos = C[v];
      B[pos] = { v, j };
      snap([11, 12], `j = ${j}: A[${j}] = ${sub(v, j)} and C[${v}] = ${pos}, so B[${pos}] = ${sub(v, j)}.`,
        { mA: { [j]: 'key' }, mC: { [v]: 'cmp' }, mB: { [pos]: 'move' }, tA: { [j]: 'j' } });
      C[v]--;
      const more = [];
      for (let t = j - 1; t >= 1; t--) if (A0[t] === v) { more.push(t); break; }
      const nxt = more.length ? ` The next ${v} to the left, ${sub(v, more[0])}, will go to B[${C[v]}], just before it.` : ` No ${v} is left in A[1 : ${j - 1}].`;
      const step = n - j;
      snap(13, `C[${v}] = ${pos} - 1 = ${C[v]}.${nxt}${fig && step < 3 ? ` (Fig. 8.2(${figL[step]}))` : ''}`,
        { mA: { [j]: 'key' }, mC: { [v]: 'key' }, tA: { [j]: 'j' } });
    }
    phase = 'done';
    const groups = [];
    for (let v = 0; v <= k; v++) {
      const g = B.slice(1).filter((x) => x.v === v);
      if (g.length > 1) groups.push(`<span style="white-space:nowrap">${g.map((x) => sub(x.v, x.j)).join(' ')}</span>`);
    }
    snap(14, `return B${fig ? ' (Fig. 8.2(f))' : ''}. Stable: equal keys keep their input order${groups.length ? ', ' + groups.join(' | ') : ''}.`);
    F.forEach((f) => (f.msg = `<span>${f.msg}</span>`));
    return F;
  }

  A.panels['d03-counting'] = function (root) {
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 395px;gap:.8rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.5rem .6rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 8.2' });
    pick.appendChild(A.el('option', { value: 'fig82' }, 'Fig. 8.2'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(pick, rnd);
    const rows = A.el('div', { style: 'display:flex;flex-direction:column;gap:.35rem;margin-top:.4rem' });
    const phaseBox = A.el('div', { style: 'margin-top:.35rem' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.2rem;gap:.45rem' });
    keyBox.innerHTML = '<span><i style="background:#f9e79f"></i>A[j], C[i]</span><span><i style="background:#f5b7b1"></i>read</span>' +
      '<span><i style="background:#aed6f1"></i>placed now</span><span><i style="background:#a9dfbf"></i>in B</span>';
    left.append(inp, rows, phaseBox, keyBox);
    const side = A.el('div', { class: 'side', style: 'font-size:.95em' });
    const code = A.el('div');
    side.append(code);
    lay.append(left, side);
    root.appendChild(lay);
    const SUB = (v, j) => `<span>${v}<sub style="font-size:.62em;color:var(--accent2)">${j}</sub></span>`;
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const a = [], c = [], b = [];
        for (let j = 1; j <= f.n; j++) a.push({ v: SUB(f.A[j], j), idx: j, cls: f.mA[j], tag: f.tA[j] || '' });
        for (let i = 0; i <= f.k; i++) c.push({ v: f.C ? f.C[i] : null, idx: i, cls: f.mC[i], tag: f.tC[i] || '' });
        for (let j = 1; j <= f.n; j++) {
          const x = f.B ? f.B[j] : null;
          b.push({ v: x ? SUB(x.v, x.j) : null, idx: j, cls: f.mB[j] || (x ? 'sorted' : '') });
        }
        const o = { w: 29, h: 27, gap: 3 };
        rows.replaceChildren(strip('A', a, o), strip('C', c, o), strip('B', b, o));
        const ph = { count: 'phase 1 (lines 2-5): count each key', prefix: 'phase 2 (lines 7-8): running sums',
          place: 'phase 3 (lines 11-13): j = n downto 1', done: 'B[1 : n] is sorted, stably' };
        phaseBox.innerHTML = `<span class="pill${f.phase === 'done' ? ' ok' : f.phase ? ' on' : ''}" style="margin:0">${ph[f.phase] || 'k = ' + f.k + ': keys are integers 0, 1, ..., ' + f.k}</span>`;
        A.codeView(code, CS_CODE, f.line);
      },
    });
    const run = (v, k, fig) => st.load(countingFrames(v, k, fig));
    pick.onchange = () => run([2, 5, 3, 0, 2, 3, 0, 3], 5, true);
    rnd.onclick = () => { pick.selectedIndex = -1; run(Array.from({ length: 8 }, () => Math.floor(Math.random() * 6)), 5, false); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run([2, 5, 3, 0, 2, 3, 0, 3], 5, true);
  };
})();
