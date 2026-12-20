/* D01 Foundations: INSERTION-SORT with its loop invariant (CLRS 2.1);
   GALE-SHAPLEY on the CLRS 25.2 examples. */
(function () {
  'use strict';
  const A = window.A211;

  /* ---------- INSERTION-SORT (CLRS 2.1), 1-indexed like the pseudocode ---------- */
  const INS_CODE = [
    'INSERTION-SORT(A, n)',
    '  for i = 2 to n',
    '      key = A[i]',
    '      // Insert A[i] into the sorted subarray A[1 : i - 1].',
    '      j = i - 1',
    '      while j > 0 and A[j] > key',
    '          A[j + 1] = A[j]',
    '          j = j - 1',
    '      A[j + 1] = key',
  ];

  function insertionFrames(input) {
    const a = input.slice(), n = a.length, F = [];
    const snap = (line, msg, extra) => {
      const f = Object.assign({ a: a.slice(), line, msg, cls: {}, tags: {}, base: 1 }, extra || {});
      F.push(f);
    };
    const sortedUpTo = (k) => { const c = {}; for (let t = 0; t < k; t++) c[t] = 'sorted'; return c; };
    snap(0, `Start: A has n = ${n} elements. A[1 : 1] is trivially sorted.`, { cls: sortedUpTo(1) });
    for (let i = 1; i < n; i++) {
      const key = a[i];
      snap(1, `Loop invariant holds: A[1 : ${i}] holds the original first ${i} elements, in sorted order.`, { cls: sortedUpTo(i), tags: { [i]: 'i' }, inv: i });
      snap(2, `key = A[${i + 1}] = ${key}`, { cls: Object.assign(sortedUpTo(i), { [i]: 'key' }), tags: { [i]: 'i' }, key, inv: i });
      let j = i - 1;
      a[i] = null;
      snap(4, `j = ${j + 1}; A[${i + 1}] is now a hole waiting for key`, { cls: Object.assign(sortedUpTo(i), { [i]: 'hole' }), tags: { [j]: 'j' }, key, inv: i });
      while (j >= 0 && a[j] > key) {
        snap(5, `A[${j + 1}] = ${a[j]} > key = ${key}: shift right`, { cls: Object.assign(sortedUpTo(i + 1), { [j]: 'cmp', [j + 1]: 'hole' }), tags: { [j]: 'j' }, key, inv: i });
        a[j + 1] = a[j]; a[j] = null;
        snap(6, `A[${j + 2}] = A[${j + 1}]`, { cls: Object.assign(sortedUpTo(i + 1), { [j + 1]: 'move', [j]: 'hole' }), tags: { [j]: 'j' }, key, inv: i });
        j--;
        snap(7, `j = j - 1 = ${j + 1}`, { cls: Object.assign(sortedUpTo(i + 1), { [j + 1]: 'hole' }), tags: j >= 0 ? { [j]: 'j' } : {}, key, inv: i });
      }
      const why = j >= 0 ? `A[${j + 1}] = ${a[j]} ≤ key, stop` : 'j = 0, stop';
      snap(5, `${why}`, { cls: Object.assign(sortedUpTo(i + 1), { [j + 1]: 'hole' }, j >= 0 ? { [j]: 'cmp' } : {}), tags: j >= 0 ? { [j]: 'j' } : {}, key, inv: i });
      a[j + 1] = key;
      snap(8, `A[${j + 2}] = key = ${key}. Now A[1 : ${i + 1}] is sorted: the invariant is maintained.`, { cls: Object.assign(sortedUpTo(i + 1), { [j + 1]: 'key' }), key, inv: i + 1 });
    }
    snap(1, `Termination: i = n + 1, so A[1 : n] is sorted. Done.`, { cls: sortedUpTo(n), inv: n });
    return F;
  }

  A.panels['d01-insertion'] = function (root) {
    const lay = A.el('div', { class: 'layout' });
    const left = A.el('div', { class: 'panel' });
    const arr = A.el('div');
    const keyBox = A.el('div', { class: 'legend' });
    const inp = A.el('div', { class: 'controls' });
    const field = A.el('input', { type: 'text', value: '5, 2, 4, 6, 1, 3', size: '22', 'aria-label': 'input array' });
    const load = A.el('button', { class: 'btn reset', type: 'button' }, 'Load');
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    inp.append(A.el('span', { class: 'counter' }, 'A ='), field, load, rnd);
    left.append(inp, arr, keyBox);
    const side = A.el('div', { class: 'side' });
    const code = A.el('div');
    const inv = A.el('div', { class: 'card' });
    side.append(code, inv);
    lay.append(left, side);
    root.appendChild(lay);
    keyBox.innerHTML = '<span><i style="background:#a9dfbf"></i>sorted prefix A[1 : i-1]</span><span><i style="background:#f9e79f"></i>key</span><span><i style="background:#f5b7b1"></i>compare</span><span><i style="background:#aed6f1"></i>shifted</span>';
    const st = new A.Stepper(root, {
      controlsHost: left, statusHost: left,
      render: (f) => {
        A.arrayView(arr, f, { height: 110 });
        A.codeView(code, INS_CODE, f.line);
        inv.innerHTML = `<div class="title">Loop invariant</div>At the start of each iteration of the <b>for</b> loop, A[1 : i-1] consists of the elements originally in A[1 : i-1], but in sorted order.` +
          (f.key !== undefined ? `<div style="margin-top:.35rem">key = <b>${f.key}</b></div>` : '') +
          (f.inv ? `<div>sorted prefix length = <b>${f.inv}</b></div>` : '');
      },
    });
    const parse = () => field.value.split(/[\s,]+/).filter(Boolean).map(Number).filter((x) => !Number.isNaN(x)).slice(0, 12);
    load.onclick = () => { const v = parse(); if (v.length) st.load(insertionFrames(v)); };
    rnd.onclick = () => { const v = Array.from({ length: 7 }, () => 1 + Math.floor(Math.random() * 20)); field.value = v.join(', '); st.load(insertionFrames(v)); };
    st.load(insertionFrames(parse()));
  };

  /* ---------- GALE-SHAPLEY (CLRS 25.2, woman-oriented; KT 1.1) ----------
     Instances are the ones in CLRS 25.2. For the Wanda/Emma/... example the
     free woman chosen in line 2 follows the textbook's trace exactly. */
  const GS_SETS = {
    clrs: {
      label: 'CLRS 25.2 example (women propose)',
      P: { Wanda: ['Brent', 'Hank', 'Oscar', 'Davis'], Emma: ['Davis', 'Hank', 'Oscar', 'Brent'],
           Lacey: ['Brent', 'Davis', 'Hank', 'Oscar'], Karen: ['Brent', 'Hank', 'Davis', 'Oscar'] },
      R: { Oscar: ['Wanda', 'Karen', 'Lacey', 'Emma'], Davis: ['Wanda', 'Lacey', 'Karen', 'Emma'],
           Brent: ['Lacey', 'Karen', 'Wanda', 'Emma'], Hank: ['Lacey', 'Wanda', 'Emma', 'Karen'] },
      order: ['Wanda', 'Emma', 'Lacey', 'Karen', 'Karen', 'Wanda', 'Karen', 'Emma', 'Emma'],
    },
    friendsW: {
      label: 'Three stable matchings: women propose',
      P: { Monica: ['Chandler', 'Joey', 'Ross'], Phoebe: ['Joey', 'Ross', 'Chandler'], Rachel: ['Ross', 'Chandler', 'Joey'] },
      R: { Chandler: ['Phoebe', 'Rachel', 'Monica'], Joey: ['Rachel', 'Monica', 'Phoebe'], Ross: ['Monica', 'Phoebe', 'Rachel'] },
    },
    friendsM: {
      label: 'Same instance: men propose',
      P: { Chandler: ['Phoebe', 'Rachel', 'Monica'], Joey: ['Rachel', 'Monica', 'Phoebe'], Ross: ['Monica', 'Phoebe', 'Rachel'] },
      R: { Monica: ['Chandler', 'Joey', 'Ross'], Phoebe: ['Joey', 'Ross', 'Chandler'], Rachel: ['Ross', 'Chandler', 'Joey'] },
    },
  };

  function gsFrames(set) {
    const props = Object.keys(set.P), F = [];
    const next = Object.fromEntries(props.map((p) => [p, 0]));
    const match = {};                      // receiver -> proposer
    const rank = (r, p) => set.R[r].indexOf(p);
    let free = props.slice(), count = 0;
    const tried = Object.fromEntries(props.map((p) => [p, []]));
    const snap = (line, msg, hot) => F.push({ line, msg, hot: hot || {}, count,
      match: Object.assign({}, match), free: free.slice(), tried: JSON.parse(JSON.stringify(tried)) });
    snap(1, 'Line 1: everyone starts out free.');
    while (free.length) {
      const p = set.order ? set.order[count] : free[0];
      const r = set.P[p][next[p]++];
      count++;
      tried[p].push(r);
      snap(3, `Line 3: ${p} proposes to ${r}, the first on ${p}'s list not yet proposed to.`, { p, r, kind: 'propose' });
      if (!(r in match)) {
        match[r] = p; free = free.filter((x) => x !== p);
        snap(5, `Line 5: ${r} is free, so ${p} and ${r} become engaged.`, { p, r, kind: 'accept' });
      } else if (rank(r, p) < rank(r, match[r])) {
        const old = match[r]; match[r] = p;
        free = free.filter((x) => x !== p); free.push(old);
        snap(7, `Lines 6-8: ${r} prefers ${p} to ${old}. ${r} breaks the engagement to ${old}, who becomes free.`, { p, r, kind: 'swap', old });
      } else {
        snap(9, `Line 9: ${r} prefers ${match[r]} and rejects ${p}, who remains free.`, { p, r, kind: 'reject' });
      }
    }
    snap(10, `Line 10: nobody is free after ${count} proposals (at most n² = ${props.length ** 2}). Return the engaged pairs: a stable matching.`, { done: true });
    return F;
  }

  // verbatim CLRS 4e p. 719; one row per CLRS line (long lines wrap in the panel)
  const GS_CODE = [
    'GALE-SHAPLEY(men, women, rankings)',
    '  assign each woman and man as free',
    '  while some woman w is free',
    "      let m be the first man on w's ranked list to whom she has not proposed",
    '      if m is free',
    '          w and m become engaged to each other (and not free)',
    "      elseif m ranks w higher than the woman w' he is currently engaged to",
    "          m breaks the engagement to w', who becomes free",
    '          w and m become engaged to each other (and not free)',
    '      else m rejects w, with w remaining free',
    '  return the stable matching consisting of the engaged pairs',
  ];
  // frame line -> highlighted CLRS line(s); the "trade up" frame covers lines 6-8
  const GS_ROW = { 1: 1, 3: 3, 5: 5, 7: [6, 7, 8], 9: 9, 10: 10 };

  A.panels['d01-gs'] = function (root) {
    // wide code column (CLRS comments are long), rankings table under the code
    const lay = A.el('div', { class: 'layout wide-code' });
    const left = A.el('div', { class: 'panel' });
    const pick = A.el('select', { 'aria-label': 'instance' });
    Object.entries(GS_SETS).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const top = A.el('div', { class: 'controls' });
    top.append(pick);
    const canvas = A.el('div', { class: 'gcanvas', style: 'height:215px' });
    left.append(top, canvas);
    const side = A.el('div', { class: 'side' });
    const code = A.el('div');
    const tbl = A.el('div', { class: 'card' });
    side.append(code, tbl);
    lay.append(left, side);
    root.appendChild(lay);
    let set = GS_SETS.clrs, nodes = {};
    const layout = () => {
      nodes = {};
      const props = Object.keys(set.P), recv = Object.keys(set.R), gap = 200 / Math.max(props.length, 1);
      props.forEach((p, k) => (nodes[p] = { x: 125, y: 28 + k * gap, label: p[0], name: p, anchor: 'end' }));
      recv.forEach((r, k) => (nodes[r] = { x: 335, y: 28 + k * gap, label: r.slice(0, r === 'Ross' || r === 'Rachel' ? 2 : 1), name: r }));
    };
    const st = new A.Stepper(root, {
      controlsHost: left, statusHost: left, delay: 1500,
      render: (f) => {
        const edges = [], ecls = {}, ncls = {};
        Object.entries(f.match).forEach(([r, p]) => { edges.push({ u: p, v: r }); ecls[p + '-' + r] = 'chosen'; ncls[p] = 'ok'; ncls[r] = 'ok'; });
        if (f.hot.p) {
          const k = f.hot.p + '-' + f.hot.r;
          if (!(f.hot.r in f.match) || f.match[f.hot.r] !== f.hot.p) edges.push({ u: f.hot.p, v: f.hot.r });
          ecls[k] = f.hot.kind === 'reject' ? 'reject' : (f.hot.kind === 'propose' ? 'active' : 'chosen');
          ncls[f.hot.p] = 'cur';
          if (f.hot.old) ncls[f.hot.old] = 'bad';
        }
        A.graphView(canvas, { nodes, edges, w: 470, h: 215, directed: false, r: 15 }, { node: ncls, edge: ecls });
        A.codeView(code, GS_CODE, GS_ROW[f.line]);
        const props = Object.keys(set.P), recv = Object.keys(set.R);
        const row = (who, list, crossed) => `<tr><th>${who}</th>${list.map((x) => `<td class="${crossed && crossed.includes(x) ? 'dep' : ''}">${x}</td>`).join('')}</tr>`;
        tbl.innerHTML = `<div class="title">Rankings, best first · shaded = proposed to · ${f.count}</div><table class="tbl">` +
          props.map((p) => row(p, set.P[p], f.tried[p])).join('') + recv.map((r) => row(r, set.R[r])).join('') + '</table>';
      },
    });
    pick.onchange = () => { set = GS_SETS[pick.value]; layout(); st.load(gsFrames(set)); };
    layout();
    st.load(gsFrames(set));
  };
})();
