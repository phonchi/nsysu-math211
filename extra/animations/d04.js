/* D04 Dynamic programming (CLRS 4e Chapter 14; KT 6.4):
   rod cutting bottom up, with the first-piece table s and PRINT-CUT-ROD-SOLUTION (14.1);
   MATRIX-CHAIN-ORDER and PRINT-OPTIMAL-PARENS (14.2);
   LCS-LENGTH and PRINT-LCS (14.4); the 0/1 knapsack table (after KT 6.4). */
(function () {
  'use strict';
  const A = window.A211;

  /* codeView, plus subscripts: "_{...}" in a pseudocode line is set as a subscript
     (CLRS writes x_i, p_{i-1}, A_{i:k}); everything else is plain text. */
  function code(host, lines, active) {
    A.codeView(host, lines, active);
    host.querySelectorAll('.ln').forEach((ln) => {
      if (ln.innerHTML.indexOf('_{') >= 0) ln.innerHTML = ln.innerHTML.replace(/_\{([^}]*)\}/g, '<sub style="font-size:.75em;line-height:0">$1</sub>');
    });
  }
  /* Compact DP table with the shared .tbl classes. rows: arrays of cells; a cell is a
     value or {v, cls, th, style}. null/undefined -> unfilled (·); {blank:true} -> unused cell. */
  const PAD = 'padding:.1rem .3rem;min-width:1.5em;';
  function table(rows, font, lh) {
    let h = `<table class="tbl" style="font-size:${font || '.72em'};line-height:${lh || 1.25};margin:.2rem 0">`;
    rows.forEach((r) => {
      h += '<tr>';
      r.forEach((c) => {
        if (c === null || c === undefined || typeof c !== 'object') c = { v: c };
        const tag = c.th ? 'th' : 'td';
        let cls = c.cls || '', v = c.v, st = PAD + (c.style || '');
        if (c.blank) { v = ''; st += 'border-color:transparent;background:transparent;'; }
        else if (v === null || v === undefined) { v = '·'; cls += ' empty'; }
        h += `<${tag}${cls.trim() ? ` class="${cls.trim()}"` : ''} style="${st}">${v}</${tag}>`;
      });
      h += '</tr>';
    });
    return h + '</table>';
  }
  const sub = (x) => `<sub>${x}</sub>`;
  // the status bar is a flex row: keep each message in one inline box
  const wrapMsgs = (F) => { F.forEach((f) => (f.msg = `<span>${f.msg || ''}</span>`)); return F; };
  const HL = 'background:var(--highlight);color:var(--accent);';
  const OUTLINE = 'box-shadow:inset 0 0 0 2px var(--accent3);';
  function shell(root, codeCol) {
    // Constant panel height (about 492 px with margins): A211.fitFrame adds 4 px to the
    // iframe each time the body changes height, so a panel whose height changes from
    // frame to frame would make the iframe creep taller while stepping.
    root.style.minHeight = '457px';
    const lay = A.el('div', { class: 'layout wide-code', style: codeCol ? `grid-template-columns:minmax(0,1fr) ${codeCol}px` : '' });
    const left = A.el('div', { class: 'panel' });
    const side = A.el('div', { class: 'side' });
    lay.append(left, side);
    root.appendChild(lay);
    return { left, side };
  }
  const caption = (t) => A.el('div', { class: 'counter', style: 'margin:0;font-size:.7em;line-height:1.3' }, t);

  /* ======================= Rod cutting (CLRS 14.1) ======================= */
  // verbatim CLRS 4e pp. 369 and 372
  const BU_CODE = [
    'BOTTOM-UP-CUT-ROD(p, n)',
    '  let r[0 : n] be a new array // will remember solution values in r',
    '  r[0] = 0',
    '  for j = 1 to n      // for increasing rod length j',
    '      q = -∞',
    '      for i = 1 to j  // i is the position of the first cut',
    '          q = max {q, p[i] + r[j - i]}',
    '      r[j] = q        // remember the solution value for length j',
    '  return r[n]',
  ];
  const EXT_CODE = [
    'EXTENDED-BOTTOM-UP-CUT-ROD(p, n)',
    '  let r[0 : n] and s[1 : n] be new arrays',
    '  r[0] = 0',
    '  for j = 1 to n      // for increasing rod length j',
    '      q = -∞',
    '      for i = 1 to j  // i is the position of the first cut',
    '          if q < p[i] + r[j - i]',
    '              q = p[i] + r[j - i]',
    '              s[j] = i  // best cut location so far for length j',
    '      r[j] = q        // remember the solution value for length j',
    '  return r and s',
  ];
  const PRINT_ROD_CODE = [
    'PRINT-CUT-ROD-SOLUTION(p, n)',
    '  (r, s) = EXTENDED-BOTTOM-UP-CUT-ROD(p, n)',
    '  while n > 0',
    '      print s[n]      // cut location for length n',
    '      n = n - s[n]    // length of the remainder of the rod',
  ];
  const ROD_P = [1, 5, 8, 9, 10, 17, 17, 20, 24, 30];       // Figure 14.1: p[1 : 10]
  const ROD_R = [0, 1, 5, 8, 10, 13, 17, 18, 22, 25, 30];   // r_0 .. r_10 as listed in CLRS 14.1

  function rodFrames(n, ext) {
    const p = [null].concat(ROD_P.slice(0, n));
    const r = Array(n + 1).fill(null), s = Array(n + 1).fill(null), F = [];
    let j = null, i = null, q = null, cand = {}, best = null, out = [], rem = null, phase = 'fill', proc = 'main';
    const snap = (line, msg, o) => F.push(Object.assign({ n, ext, phase, proc, r: r.slice(), s: s.slice(), j, i, q, best,
      cand: Object.assign({}, cand), out: out.slice(), rem, line, msg }, o || {}));
    const fq = (x) => (x === -Infinity ? '−∞' : String(x));
    snap(0, `${ext ? 'EXTENDED-BOTTOM-UP-CUT-ROD' : 'BOTTOM-UP-CUT-ROD'}(p, ${n}), prices of Figure 14.1: solve the subproblems j = 0, 1, …, ${n} in order of increasing size.`);
    r[0] = 0;
    snap([1, 2], `New array r[0 : ${n}]${ext ? ` and s[1 : ${n}]` : ''}; r[0] = 0, since a rod of length 0 earns no revenue.`);
    for (j = 1; j <= n; j++) {
      q = -Infinity; i = null; cand = {}; best = null;
      snap([3, 4], `j = ${j}: q = −∞. Try every first piece i = 1, …, ${j}; the remainder j − i is a smaller subproblem, already solved.`);
      for (i = 1; i <= j; i++) {
        const v = p[i] + r[j - i], old = q, sum = `p[${i}] + r[${j - i}] = ${p[i]} + ${r[j - i]} = ${v}`;
        cand[i] = v;
        if (v > q) { q = v; best = i; if (ext) s[j] = i; }
        if (ext) {
          if (best === i) snap([6, 7, 8], `i = ${i}: ${sum} &gt; q = ${fq(old)}, so q = ${v} and s[${j}] = ${i} (best first piece so far).`, { take: true });
          else snap(6, `i = ${i}: ${sum} is not &gt; q = ${q}; s[${j}] stays ${best}.`);
        } else {
          snap(6, `i = ${i}: q = max {${fq(old)}, ${sum}} = ${q}.`, { take: best === i });
        }
      }
      i = null;
      r[j] = q;
      const ok = r[j] === ROD_R[j] ? `matches CLRS r${sub(j)} = ${ROD_R[j]} ✓` : `CLRS has r${sub(j)} = ${ROD_R[j]} ✗`;
      snap(ext ? 9 : 7, `r[${j}] = q = ${q}${ext ? `, best first piece s[${j}] = ${s[j]}` : ''}: ${ok}.`, { setR: true });
    }
    j = null; cand = {}; best = null;
    if (!ext) {
      snap(8, `return r[${n}] = ${r[n]}. Θ(n²) time: the doubly nested loop does 1 + 2 + … + n = ${n * (n + 1) / 2} iterations of line 6.`, { done: true });
      return wrapMsgs(F);
    }
    snap(10, `return r and s. r[${n}] = ${r[n]}; s[j] is the size of the first piece in an optimal cut of a rod of length j.`);
    phase = 'print'; proc = 'print'; rem = n;
    snap(1, `PRINT-CUT-ROD-SOLUTION(p, ${n}): line 1 computes the tables r and s above; now follow s from n = ${n}.`);
    while (rem > 0) {
      const piece = s[rem];
      out.push(piece);
      snap([2, 3], `n = ${rem} &gt; 0: print s[${rem}] = ${piece}, the first piece of an optimal cut of length ${rem}.`, { at: rem });
      const old = rem;
      rem -= piece;
      snap(4, `n = ${old} − s[${old}] = ${old} − ${piece} = ${rem}: continue with the remainder of the rod.`, { at: rem > 0 ? rem : null });
    }
    const tot = out.reduce((a, x) => a + p[x], 0);
    snap(2, `n = 0: stop. Pieces ${out.join(' + ')} = ${n} earn ${out.map((x) => `p[${x}]`).join(' + ')} = ${tot} = r[${n}]${tot === ROD_R[n] ? ' ✓' : ' ✗'}.`, { done: true });
    return wrapMsgs(F);
  }

  A.panels['d04-rod'] = function (root) {
    const { left, side } = shell(root, 470);
    const top = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pickN = A.el('select', { 'aria-label': 'rod length n', title: 'rod length n' });
    for (let k = 1; k <= 10; k++) pickN.appendChild(A.el('option', { value: String(k) }, `n = ${k}`));
    pickN.value = '8';
    const pickP = A.el('select', { 'aria-label': 'procedure', title: 'procedure' });
    pickP.appendChild(A.el('option', { value: 'ext' }, 'EXTENDED'));
    pickP.appendChild(A.el('option', { value: 'bu' }, 'BOTTOM-UP'));
    pickP.title = 'EXTENDED-BOTTOM-UP-CUT-ROD + PRINT-CUT-ROD-SOLUTION, or BOTTOM-UP-CUT-ROD alone';
    top.append(pickN, pickP);
    const strip = A.el('div', { style: 'display:flex;align-items:center;gap:2px;margin:.4rem 0 .1rem;height:1.6em;font-size:.95em' });
    const tbl = A.el('div');
    left.append(top, strip, tbl);
    const c1 = A.el('div'), c2 = A.el('div');
    side.append(c1, c2);
    // pieces of the rod, drawn to scale inside a bar of length n
    const piece = (len, n, cls, label, title) => `<span class="pill ${cls}" title="${title || ''}" style="margin:0;padding:.05rem 0;flex:0 0 ${(100 * len) / n}%;min-width:0;box-sizing:border-box;text-align:center;white-space:nowrap;overflow:hidden">${label}</span>`;
    const bar = (inner) => `<span style="flex:1 1 auto;min-width:0;display:flex;gap:0">${inner}</span>`;
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const n = f.n, p = [null].concat(ROD_P);
        // the rod: current split (first piece i | remainder j − i), or the pieces printed so far
        let h = '';
        const lab = (t) => `<span class="counter" style="margin:0 .3rem 0 0;flex:0 0 3.6em;white-space:nowrap">${t}</span>`;
        if (f.phase === 'fill' && f.j && f.i) {
          h = lab(`j = ${f.j}`) + bar(piece(f.i, n, 'on', f.i, 'first piece i') + (f.j > f.i ? piece(f.j - f.i, n, '', f.j - f.i, `remainder of length ${f.j - f.i}: earns r[${f.j - f.i}]`) : ''));
        } else if (f.phase === 'fill' && f.j && f.setR && f.best) {
          h = lab(`j = ${f.j}`) + bar(piece(f.best, n, 'ok', f.best) + (f.j > f.best ? piece(f.j - f.best, n, '', f.j - f.best, `remainder of length ${f.j - f.best}: earns r[${f.j - f.best}]`) : ''));
        } else if (f.phase === 'print') {
          const rest = n - f.out.reduce((a, x) => a + x, 0);
          h = lab(`n = ${n}`) + bar(f.out.map((x) => piece(x, n, 'ok', x, 'printed piece')).join('') + (rest > 0 ? piece(rest, n, '', rest, 'still to cut') : ''));
        } else {
          h = `<span class="counter" style="margin:0;font-size:.7em">rod j = piece i + rest j − i</span>`;
        }
        strip.innerHTML = h;
        // table r, s and the candidates p[i] + r[j − i] for the current j
        const rows = [[{ th: true, v: 'i' }, { th: true, v: 'p[i]' }, { th: true, v: 'r[i]' }]
          .concat(f.ext ? [{ th: true, v: 's[i]' }] : [])
          .concat([{ th: true, v: 'p[i] +<br>r[j − i]', style: 'white-space:nowrap' }])];
        for (let k = 0; k <= n; k++) {
          const pc = { v: k ? p[k] : '–' }, rc = { v: f.r[k] }, sc = { v: k ? f.s[k] : '–' }, cc = { v: f.cand[k] !== undefined ? f.cand[k] : '' };
          if (f.cand[k] === undefined) cc.blank = !(f.j && k >= 1 && k <= f.j);
          if (f.cand[k] === undefined && f.j && k >= 1 && k <= f.j) cc.v = null;
          if (f.phase === 'fill' && f.j) {
            if (f.i === k) { pc.cls = 'dep'; cc.cls = f.take ? 'path' : 'cur'; if (f.take) cc.style = OUTLINE; }
            if (f.i && k === f.j - f.i) rc.cls = 'dep';
            if (f.best === k && f.i !== k) cc.cls = 'path';
            if (f.setR && k === f.j) { rc.cls = 'cur'; sc.cls = f.ext ? 'cur' : ''; }
          }
          if (f.phase === 'print') {
            if (f.at === k) { sc.cls = 'cur'; rc.cls = 'dep'; }
          }
          if (f.done && f.ext) {
            let m = n; while (m > 0) { if (m === k) { sc.cls = 'path'; } m -= f.s[m]; }
          }
          const row = [{ th: true, v: k }, pc, rc].concat(f.ext ? [sc] : []).concat([cc]);
          rows.push(row);
        }
        tbl.innerHTML = table(rows, '.72em');
        if (f.ext) {
          code(c1, EXT_CODE, f.proc === 'main' ? f.line : undefined);
          code(c2, PRINT_ROD_CODE, f.proc === 'print' ? f.line : undefined);
          c2.style.display = '';
        } else {
          code(c1, BU_CODE, f.line);
          c2.style.display = 'none';
        }
      },
    });
    root._st = st;
    const run = () => st.load(rodFrames(Number(pickN.value), pickP.value === 'ext'));
    pickN.onchange = run;
    pickP.onchange = run;
    run();
  };

  /* ======================= Matrix-chain multiplication (CLRS 14.2) ======================= */
  // verbatim CLRS 4e pp. 378 and 381
  const MCO_CODE = [
    'MATRIX-CHAIN-ORDER(p, n)',
    '  let m[1 : n, 1 : n] and s[1 : n - 1, 2 : n] be new tables',
    '  for i = 1 to n              // chain length 1',
    '      m[i, i] = 0',
    '  for l = 2 to n              // l is the chain length',
    '      for i = 1 to n - l + 1  // chain begins at A_{i}',
    '          j = i + l - 1       // chain ends at A_{j}',
    '          m[i, j] = ∞',
    '          for k = i to j - 1  // try A_{i:k} A_{k+1:j}',
    '              q = m[i, k] + m[k + 1, j] + p_{i-1} p_{k} p_{j}',
    '              if q < m[i, j]',
    '                  m[i, j] = q // remember this cost',
    '                  s[i, j] = k // remember this index',
    '  return m and s',
  ];
  const POP_CODE = [
    'PRINT-OPTIMAL-PARENS(s, i, j)',
    '  if i == j',
    '      print "A"_{i}',
    '  else print "("',
    '      PRINT-OPTIMAL-PARENS(s, i, s[i, j])',
    '      PRINT-OPTIMAL-PARENS(s, s[i, j] + 1, j)',
    '      print ")"',
  ];
  const MCO_SETS = {
    fig145: { label: 'Fig. 14.5', p: [30, 35, 15, 5, 10, 20, 25], src: 'Figure 14.5', expect: { m: 15125, par: '((A1(A2A3))((A4A5)A6))' } },
    text3: { label: '10×100×5×50', p: [10, 100, 5, 50], src: 'the 3-matrix example in 14.2', expect: { m: 7500, par: '((A1A2)A3)' } },
  };
  const parHtml = (toks) => toks.map((t) => (t[0] === 'A' ? `A${sub(t.slice(1))}` : t)).join('');

  function mcoFrames(S) {
    const p = S.p, n = p.length - 1, F = [];
    const m = Array.from({ length: n + 1 }, () => Array(n + 1).fill(null));
    const s = Array.from({ length: n + 1 }, () => Array(n + 1).fill(null));
    let cur = null, kk = null, cands = [], phase = 'fill', call = null, out = [], visited = [], proc = 'main';
    const snap = (line, msg, o) => F.push(Object.assign({ n, p, phase, proc, m: m.map((r) => r.slice()), s: s.map((r) => r.slice()),
      cur, k: kk, cands: cands.slice(), call, out: out.slice(), visited: visited.slice(), line, msg }, o || {}));
    const fm = (x) => (x === Infinity ? '∞' : String(x));
    snap(0, `MATRIX-CHAIN-ORDER(p, ${n}) for ${S.src}: A${sub('i')} is p${sub('i−1')} × p${sub('i')}. Fill m and s by increasing chain length l.`);
    for (let i = 1; i <= n; i++) m[i][i] = 0;
    snap([2, 3], `m[i, i] = 0 for i = 1, …, ${n}: a chain of one matrix needs no scalar multiplications.`);
    for (let l = 2; l <= n; l++) {
      for (let i = 1; i <= n - l + 1; i++) {
        const j = i + l - 1;
        m[i][j] = Infinity; cands = []; kk = null; cur = [i, j];
        snap([4, 5, 6, 7], `l = ${l}, i = ${i}, j = ${j}: cheapest way to compute A${sub(`${i}:${j}`)}; start with m[${i}, ${j}] = ∞ and try every split k = ${i}, …, ${j - 1}.`);
        for (let k = i; k <= j - 1; k++) {
          const q = m[i][k] + m[k + 1][j] + p[i - 1] * p[k] * p[j], old = m[i][j], better = q < old;
          kk = k;
          cands.push({ k, a: m[i][k], b: m[k + 1][j], pi: p[i - 1], pk: p[k], pj: p[j], q });
          if (better) { m[i][j] = q; s[i][j] = k; }
          const expr = `q = m[${i}, ${k}] + m[${k + 1}, ${j}] + p${sub(i - 1)}p${sub(k)}p${sub(j)} = ${m[i][k]} + ${m[k + 1][j]} + ${p[i - 1]}·${p[k]}·${p[j]} = ${q}`;
          snap(better ? [8, 9, 10, 11, 12] : [8, 9, 10], `k = ${k}: ${expr}` + (better
            ? ` &lt; ${fm(old)}, so m[${i}, ${j}] = ${q} and s[${i}, ${j}] = ${k}.`
            : ` ≥ m[${i}, ${j}] = ${m[i][j]}: no change.`), { better });
        }
      }
    }
    cur = null; kk = null; cands = [];
    const ok = S.expect && m[1][n] === S.expect.m ? ' ✓' : '';
    snap(13, `return m and s. m[1, ${n}] = ${m[1][n]}${ok} scalar multiplications; s[1, ${n}] = ${s[1][n]} is where the last multiplication splits A${sub(`1:${n}`)}.`);
    phase = 'print'; proc = 'print';
    (function pop(i, j) {
      call = [i, j];
      if (i === j) {
        out.push('A' + i);
        snap([1, 2], `PRINT-OPTIMAL-PARENS(s, ${i}, ${i}): i == j, print A${sub(i)}.`);
        return;
      }
      visited.push([i, j]);
      const k = s[i][j];
      out.push('(');
      snap([3, 4], `PRINT-OPTIMAL-PARENS(s, ${i}, ${j}): print "(", then split at s[${i}, ${j}] = ${k}: recurse on A${sub(`${i}:${k}`)}.`);
      pop(i, k);
      call = [i, j];
      snap(5, `Back in the call for (${i}, ${j}): now the right part, PRINT-OPTIMAL-PARENS(s, ${k + 1}, ${j}).`);
      pop(k + 1, j);
      call = [i, j];
      out.push(')');
      snap(6, `Back in the call for (${i}, ${j}): print ")". A${sub(`${i}:${j}`)} = (A${sub(`${i}:${k}`)}A${sub(`${k + 1}:${j}`)}) is done.`);
    })(1, n);
    call = null;
    const s1 = out.join(''), ok2 = S.expect && s1 === S.expect.par ? ` (as in CLRS ✓)` : '';
    snap(undefined, `Optimal parenthesization ${parHtml(out)}${ok2}: ${m[1][n]} scalar multiplications. Θ(n³) time, Θ(n²) space for m and s.`, { done: true });
    return wrapMsgs(F);
  }

  A.panels['d04-matrix-chain'] = function (root) {
    const { left, side } = shell(root, 448);
    const top = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'dimensions', title: 'matrix dimensions p' });
    Object.entries(MCO_SETS).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const pline = A.el('span', { class: 'mono', style: 'font-size:.74em' });
    top.append(pick, pline);
    const mt = A.el('div'), stb = A.el('div');
    left.append(top, mt, stb, caption('Row i, column j (CLRS Fig. 14.5 is rotated 45°).'));
    const c1 = A.el('div');
    const card = A.el('div', { class: 'card', style: 'padding:.35rem .5rem' });
    side.append(c1, card);
    let S = MCO_SETS.fig145;
    const st = new A.Stepper(root, {
      delay: 1200,
      render: (f) => {
        const n = f.n, p = f.p;
        const hot = {};
        if (f.phase === 'fill' && f.cur && f.k) { hot[f.cur[0] - 1] = 1; hot[f.k] = 1; hot[f.cur[1]] = 1; }
        pline.innerHTML = 'p = ⟨' + p.map((x, t) => (hot[t] ? `<b style="color:var(--accent)">${x}</b>` : x)).join(', ') + '⟩';
        // m table
        const head = (lab, from) => [{ th: true, v: lab, style: 'color:var(--accent)' }].concat(Array.from({ length: n - from + 1 }, (_, t) => ({ th: true, v: `j=${t + from}` })));
        const mr = [head('m', 1)];
        for (let i = 1; i <= n; i++) {
          const row = [{ th: true, v: `i=${i}` }];
          for (let j = 1; j <= n; j++) {
            if (j < i) { row.push({ blank: true }); continue; }
            const v = f.m[i][j], c = { v: v === Infinity ? '∞' : v };
            if (f.phase === 'fill') {
              if (f.cur && f.cur[0] === i && f.cur[1] === j) c.cls = 'cur';
              else if (f.k && ((i === f.cur[0] && j === f.k) || (i === f.k + 1 && j === f.cur[1]))) c.cls = 'dep';
            } else if (f.call && f.call[0] === i && f.call[1] === j) c.cls = 'dep';
            row.push(c);
          }
          mr.push(row);
        }
        mt.innerHTML = table(mr, '.64em', 1.15);
        // s table
        const sr = [head('s', 2)];
        for (let i = 1; i <= n - 1; i++) {
          const row = [{ th: true, v: `i=${i}` }];
          for (let j = 2; j <= n; j++) {
            if (j <= i) { row.push({ blank: true }); continue; }
            const c = { v: f.s[i][j] };
            if (f.phase === 'fill' && f.cur && f.cur[0] === i && f.cur[1] === j && f.better) c.cls = 'cur';
            if (f.phase === 'print') {
              if (f.call && f.call[0] === i && f.call[1] === j) c.cls = 'cur';
              else if (f.visited.some((x) => x[0] === i && x[1] === j)) c.cls = 'path';
            }
            row.push(c);
          }
          sr.push(row);
        }
        stb.innerHTML = table(sr, '.64em', 1.15);
        // code and the side card
        code(c1, f.proc === 'print' ? POP_CODE : MCO_CODE, f.line);
        if (f.phase === 'fill') {
          if (f.cur) {
            const [i, j] = f.cur;
            const minq = f.cands.length ? Math.min(...f.cands.map((c) => c.q)) : null;
            card.innerHTML = `<div class="title">m[${i}, ${j}] = min over k of m[${i}, k] + m[k+1, ${j}] + p${sub(i - 1)}p${sub('k')}p${sub(j)}</div>` +
              '<div class="mono" style="font-size:.76em;line-height:1.3;display:grid;grid-template-columns:1fr 1fr;column-gap:.5rem;white-space:nowrap">' + (f.cands.length ? f.cands.map((c) =>
                `<div${c.q === minq ? ' style="color:var(--accent3);font-weight:700"' : ''}>k=${c.k}: ${c.a}+${c.b}+${c.pi}·${c.pk}·${c.pj} = ${c.q}${c.q === minq ? ' ✓' : ''}</div>`).join('')
                : '<div style="color:var(--muted)">m[i, j] = ∞; no split tried yet</div>') + '</div>';
          } else {
            card.innerHTML = `<div class="title">Chain</div><div class="mono" style="font-size:.85em">` +
              Array.from({ length: n }, (_, t) => `A${sub(t + 1)}: ${p[t]}×${p[t + 1]}`).join(', ') + '</div>';
          }
        } else {
          card.innerHTML = `<div class="title">PRINT-OPTIMAL-PARENS(s, 1, ${n}) prints${f.call ? ` · current call (s, ${f.call[0]}, ${f.call[1]})` : ''}</div>` +
            `<div class="mono" style="font-size:1.05em;font-weight:700;color:var(--accent2)">${parHtml(f.out) || '&nbsp;'}</div>`;
        }
      },
    });
    root._st = st;
    const run = () => st.load(mcoFrames(S));
    pick.onchange = () => { S = MCO_SETS[pick.value]; run(); };
    run();
  };

  /* ======================= Longest common subsequence (CLRS 14.4) ======================= */
  // verbatim CLRS 4e p. 397
  const LCS_CODE = [
    'LCS-LENGTH(X, Y, m, n)',
    '  let b[1 : m, 1 : n] and c[0 : m, 0 : n] be new tables',
    '  for i = 1 to m',
    '      c[i, 0] = 0',
    '  for j = 0 to n',
    '      c[0, j] = 0',
    '  for i = 1 to m        // compute table entries in row-major order',
    '      for j = 1 to n',
    '          if x_{i} == y_{j}',
    '              c[i, j] = c[i - 1, j - 1] + 1',
    '              b[i, j] = "↖"',
    '          elseif c[i - 1, j] ≥ c[i, j - 1]',
    '              c[i, j] = c[i - 1, j]',
    '              b[i, j] = "↑"',
    '          else c[i, j] = c[i, j - 1]',
    '              b[i, j] = "←"',
    '  return c and b',
  ];
  const PLCS_CODE = [
    'PRINT-LCS(b, X, i, j)',
    '  if i == 0 or j == 0',
    '      return            // the LCS has length 0',
    '  if b[i, j] == "↖"',
    '      PRINT-LCS(b, X, i - 1, j - 1)',
    '      print x_{i}          // same as y_{j}',
    '  elseif b[i, j] == "↑"',
    '      PRINT-LCS(b, X, i - 1, j)',
    '  else PRINT-LCS(b, X, i, j - 1)',
  ];
  const LCS_SETS = {
    fig148: { label: 'Fig. 14.8', X: 'ABCBDAB', Y: 'BDCABA', src: 'Figure 14.8', expect: 'BCBA' },
    bread: { label: 'BREAD', X: 'BREAD', Y: 'BEARD' },
  };

  function lcsFrames(X, Y, S) {
    const m = X.length, n = Y.length, F = [];
    const c = Array.from({ length: m + 1 }, () => Array(n + 1).fill(null));
    const b = Array.from({ length: m + 1 }, () => Array(n + 1).fill(null));
    let phase = 'fill', cur = null, deps = [], path = [], out = '', call = null, depth = 0, proc = 'main';
    const snap = (line, msg, o) => F.push(Object.assign({ X, Y, m, n, c: c.map((r) => r.slice()), b: b.map((r) => r.slice()),
      phase, proc, cur, deps, path: path.slice(), out, call, depth, line, msg }, o || {}));
    snap(0, `LCS-LENGTH(X, Y, ${m}, ${n})${S && S.src ? ` on ${S.src}` : ''}: c[i, j] = length of an LCS of the prefixes X${sub('i')} and Y${sub('j')}.`);
    for (let i = 1; i <= m; i++) c[i][0] = 0;
    snap([2, 3], 'Column 0: c[i, 0] = 0, since an LCS with the empty prefix Y<sub>0</sub> is empty.');
    for (let j = 0; j <= n; j++) c[0][j] = 0;
    snap([4, 5], 'Row 0: c[0, j] = 0. Now fill rows 1, 2, … from left to right (row-major order).');
    for (let i = 1; i <= m; i++) {
      for (let j = 1; j <= n; j++) {
        const xi = X[i - 1], yj = Y[j - 1];
        cur = [i, j];
        const xy = `x${sub(i)} = ${xi}, y${sub(j)} = ${yj}`;
        if (xi === yj) {
          c[i][j] = c[i - 1][j - 1] + 1; b[i][j] = '↖'; deps = [[i - 1, j - 1]];
          snap([8, 9, 10], `${xy}: equal, so c[${i}, ${j}] = c[${i - 1}, ${j - 1}] + 1 = ${c[i][j]} and b[${i}, ${j}] = "↖".`, { match: true });
        } else if (c[i - 1][j] >= c[i][j - 1]) {
          c[i][j] = c[i - 1][j]; b[i][j] = '↑'; deps = [[i - 1, j], [i, j - 1]];
          snap([11, 12, 13], `${xy}: differ, and c[${i - 1}, ${j}] = ${c[i - 1][j]} ≥ c[${i}, ${j - 1}] = ${c[i][j - 1]}: c[${i}, ${j}] = ${c[i][j]}, b = "↑".`);
        } else {
          c[i][j] = c[i][j - 1]; b[i][j] = '←'; deps = [[i - 1, j], [i, j - 1]];
          snap([14, 15], `${xy}: differ, and c[${i - 1}, ${j}] = ${c[i - 1][j]} &lt; c[${i}, ${j - 1}] = ${c[i][j - 1]}: c[${i}, ${j}] = ${c[i][j]}, b = "←".`);
        }
      }
    }
    cur = null; deps = [];
    snap(16, `return c and b. c[${m}, ${n}] = ${c[m][n]} is the length of an LCS of X and Y. Θ(mn) time.`);
    phase = 'trace'; proc = 'print';
    (function pr(i, j) {
      call = [i, j];
      if (i === 0 || j === 0) {
        snap([1, 2], `PRINT-LCS(b, X, ${i}, ${j}): ${i === 0 ? 'i' : 'j'} = 0, return. Now the pending calls print their letters on the way back.`);
        return;
      }
      path.push([i, j]);
      depth++;
      if (b[i][j] === '↖') {
        snap([3, 4], `PRINT-LCS(b, X, ${i}, ${j}): b[${i}, ${j}] = "↖", so x${sub(i)} = ${X[i - 1]} is in the LCS. First print an LCS of X${sub(i - 1)} and Y${sub(j - 1)}.`);
        pr(i - 1, j - 1);
        call = [i, j]; out += X[i - 1];
        snap(5, `Back in PRINT-LCS(b, X, ${i}, ${j}): print x${sub(i)} = ${X[i - 1]}. Printed so far: ${out}.`, { printed: [i, j] });
      } else if (b[i][j] === '↑') {
        snap([6, 7], `PRINT-LCS(b, X, ${i}, ${j}): b[${i}, ${j}] = "↑": go up to PRINT-LCS(b, X, ${i - 1}, ${j}).`);
        pr(i - 1, j);
      } else {
        snap(8, `PRINT-LCS(b, X, ${i}, ${j}): b[${i}, ${j}] = "←": go left to PRINT-LCS(b, X, ${i}, ${j - 1}).`);
        pr(i, j - 1);
      }
      depth--;
    })(m, n);
    call = null;
    const ok = S && S.expect ? (out === S.expect ? ` (CLRS: ${S.expect} ✓)` : ` (CLRS: ${S.expect} ✗)`) : '';
    snap(undefined, `PRINT-LCS(b, X, ${m}, ${n}) printed ${out || '(nothing)'}${ok}: an LCS of length ${c[m][n]}, found in O(m + n) time by following the arrows.`, { done: true });
    return wrapMsgs(F);
  }

  A.panels['d04-lcs'] = function (root) {
    const { left, side } = shell(root, 400);
    const top = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'preset' });
    Object.entries(LCS_SETS).forEach(([k, v]) => pick.appendChild(A.el('option', { value: k }, v.label)));
    const fx = A.el('input', { type: 'text', value: LCS_SETS.fig148.X, size: '6', maxlength: '8', style: 'width:6.8em', 'aria-label': 'X', title: 'X (up to 8 letters)' });
    const fy = A.el('input', { type: 'text', value: LCS_SETS.fig148.Y, size: '6', maxlength: '8', style: 'width:6.8em', 'aria-label': 'Y', title: 'Y (up to 8 letters)' });
    const load = A.el('button', { class: 'btn reset', type: 'button' }, 'Load');
    top.append(pick, fx, fy, load);
    const tbl = A.el('div');
    const info = A.el('div', { style: 'margin-top:.15rem' });
    left.append(top, tbl, info);
    const c1 = A.el('div');
    side.append(c1);
    const ARW = (a) => `<span style="color:var(--accent);font-size:.9em;margin-right:.1em">${a}</span>`;
    const st = new A.Stepper(root, {
      delay: 900,
      render: (f) => {
        const { m, n } = f;
        const on = (list, i, j) => list.some((x) => x[0] === i && x[1] === j);
        const hx = f.cur ? f.cur[0] : (f.printed ? f.printed[0] : null), hy = f.cur ? f.cur[1] : (f.printed ? f.printed[1] : null);
        const rows = [];
        rows.push([{ th: true, v: '' }, { th: true, v: 'j' }].concat(Array.from({ length: n + 1 }, (_, j) => ({ th: true, v: j }))));
        rows.push([{ th: true, v: 'i' }, { th: true, v: '' }, { th: true, v: `y${sub('j')}` }].concat(Array.from({ length: n }, (_, t) =>
          ({ th: true, v: f.Y[t], style: hy === t + 1 ? HL : '' }))));
        for (let i = 0; i <= m; i++) {
          const row = [{ th: true, v: i }, { th: true, v: i ? f.X[i - 1] : `x${sub('i')}`, style: i && hx === i ? HL : '' }];
          for (let j = 0; j <= n; j++) {
            const v = f.c[i][j], a = f.b[i][j];
            const cell = { v: v === null ? null : (a ? ARW(a) + v : v) };
            if (f.phase === 'fill') {
              if (f.cur && f.cur[0] === i && f.cur[1] === j) cell.cls = 'cur';
              else if (on(f.deps, i, j)) cell.cls = 'dep';
            } else {
              if (on(f.path, i, j)) { cell.cls = 'path'; if (a === '↖') cell.style = OUTLINE; }
              if (f.call && f.call[0] === i && f.call[1] === j) cell.cls = 'cur';
            }
            row.push(cell);
          }
          rows.push(row);
        }
        tbl.innerHTML = table(rows, '.72em', 1.15);
        const done = f.phase === 'trace' || f.done;
        info.innerHTML = (f.call ? `<span class="pill on">PRINT-LCS(b, X, ${f.call[0]}, ${f.call[1]})</span>` : '') +
          `<span class="pill${f.done ? ' ok' : ''}">LCS: ${done ? (f.out || '–') : '?'}</span>` +
          `<span class="pill">c[${m}, ${n}] = ${f.c[m][n] === null ? '?' : f.c[m][n]}</span>`;
        code(c1, f.proc === 'print' ? PLCS_CODE : LCS_CODE, f.line);
      },
    });
    root._st = st;
    const clean = (s) => s.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8);
    const run = (S) => {
      const X = clean(fx.value), Y = clean(fy.value);
      if (!X.length || !Y.length) return;
      fx.value = X; fy.value = Y;
      st.load(lcsFrames(X, Y, S && S.X === X && S.Y === Y ? S : null));
    };
    pick.onchange = () => { const S = LCS_SETS[pick.value]; fx.value = S.X; fy.value = S.Y; run(S); };
    load.onclick = () => { pick.selectedIndex = -1; run(null); };
    run(LCS_SETS.fig148);
  };

  /* ======================= 0/1 knapsack (after KT 6.4) ======================= */
  // CLRS-style pseudocode for the recurrence of Kleinberg–Tardos 6.4 (not in CLRS).
  // KT notation: item i has weight w_i and value v_i; w is the capacity of a subproblem.
  const KS_CODE = [
    'KNAPSACK(w, v, n, W)',
    '  let M[0 : n, 0 : W] be a new table',
    '  for c = 0 to W',
    '      M[0, c] = 0         // no items: value 0',
    '  for i = 1 to n          // items 1, ..., i',
    '      for c = 0 to W      // capacity c',
    '          if w_{i} > c        // item i does not fit',
    '              M[i, c] = M[i - 1, c]',
    '          else M[i, c] = max {M[i - 1, c], v_{i} + M[i - 1, c - w_{i}]}',
    '  return M',
  ];
  const KSP_CODE = [
    'PRINT-KNAPSACK-ITEMS(M, w, n, W)',
    '  for i = n downto 1',
    '      if M[i, W] ≠ M[i - 1, W]  // item i is used',
    '          print i',
    '          W = W - w_{i}           // capacity left',
  ];
  const KS_SETS = {
    main: { label: 'n = 4, W = 10', w: [1, 2, 3, 5], v: [2, 5, 7, 8], W: 10 },
    clrs: { label: 'Fig. 15.3 (10 lb units)', w: [1, 2, 3], v: [60, 100, 120], W: 5, src: 'CLRS Figure 15.3 (weights in units of 10 pounds)' },
  };
  function greedyRatio(S) {
    const n = S.w.length, order = Array.from({ length: n }, (_, t) => t).sort((a, b) => S.v[b] / S.w[b] - S.v[a] / S.w[a]);
    let cap = S.W, val = 0;
    const take = [];
    order.forEach((t) => { if (S.w[t] <= cap) { cap -= S.w[t]; val += S.v[t]; take.push(t + 1); } });
    return { take, val, order: order.map((t) => t + 1) };
  }

  function ksFrames(S) {
    const w = [null].concat(S.w), v = [null].concat(S.v), n = S.w.length, W = S.W, F = [];
    const M = Array.from({ length: n + 1 }, () => Array(W + 1).fill(null));
    let cur = null, deps = [], phase = 'fill', proc = 'main', chosen = [], cap = null, path = [], ci = null;
    const snap = (line, msg, o) => F.push(Object.assign({ n, W, S, phase, proc, M: M.map((r) => r.slice()), cur, deps, chosen: chosen.slice(), cap, path: path.slice(), ci, line, msg }, o || {}));
    snap(0, `KNAPSACK(w, v, ${n}, ${W})${S.src ? ` on ${S.src}` : ''}: M[i, c] = best value using only items 1, …, i with capacity c (item i weighs w${sub('i')}, is worth v${sub('i')}).`);
    for (let x = 0; x <= W; x++) M[0][x] = 0;
    snap([2, 3], 'Row 0: with no items the value is 0 for every capacity c.');
    for (let i = 1; i <= n; i++) {
      for (let x = 0; x <= W; x++) {
        cur = [i, x]; ci = i;
        if (w[i] > x) {
          M[i][x] = M[i - 1][x]; deps = [[i - 1, x]];
          snap([6, 7], `i = ${i}, c = ${x}: w${sub(i)} = ${w[i]} &gt; ${x}, item ${i} does not fit: M[${i}, ${x}] = M[${i - 1}, ${x}] = ${M[i][x]}.`);
        } else {
          const skip = M[i - 1][x], take = v[i] + M[i - 1][x - w[i]];
          M[i][x] = Math.max(skip, take); deps = [[i - 1, x], [i - 1, x - w[i]]];
          snap(8, `i = ${i}, c = ${x}: max {M[${i - 1}, ${x}], v${sub(i)} + M[${i - 1}, ${x - w[i]}]} = max {${skip}, ${v[i]} + ${M[i - 1][x - w[i]]}} = ${M[i][x]}: ${take > skip ? `take item ${i}` : (take === skip ? 'tie' : `skip item ${i}`)}.`, { took: take > skip });
        }
      }
    }
    cur = null; deps = []; ci = null;
    snap(9, `return M. M[${n}, ${W}] = ${M[n][W]} is the optimal value. Θ(nW) time: pseudo-polynomial, since W takes only lg W bits to write.`);
    phase = 'trace'; proc = 'print'; cap = W;
    snap(0, `PRINT-KNAPSACK-ITEMS(M, w, ${n}, ${W}): walk back from M[${n}, ${W}]; item i was used exactly when M[i, W] differs from M[i − 1, W].`);
    for (let i = n; i >= 1; i--) {
      cur = [i, cap]; deps = [[i - 1, cap]]; ci = i; path.push([i, cap]);
      if (M[i][cap] !== M[i - 1][cap]) {
        chosen.push(i);
        const old = cap;
        cap -= w[i];
        snap([1, 2, 3, 4], `i = ${i}: M[${i}, ${old}] = ${M[i][old]} ≠ M[${i - 1}, ${old}] = ${M[i - 1][old]}, so item ${i} is used: print ${i}; W = ${old} − ${w[i]} = ${cap}.`, { cap: old, capAfter: cap });
      } else {
        snap([1, 2], `i = ${i}: M[${i}, ${cap}] = M[${i - 1}, ${cap}] = ${M[i][cap]}, so item ${i} is not needed.`);
      }
    }
    path.push([0, cap]);
    cur = null; deps = []; ci = null;
    const g = greedyRatio(S), set = chosen.slice().sort((a, b) => a - b);
    const wt = set.reduce((a, t) => a + w[t], 0), gw = g.take.reduce((a, t) => a + w[t], 0);
    snap(undefined, `DP: items {${set.join(', ')}}, weight ${wt}, value ${M[n][W]}. Greedy by v${sub('i')}/w${sub('i')} takes {${g.take.join(', ')}}, weight ${gw}, value ${g.val} &lt; ${M[n][W]}: not optimal for 0/1 knapsack.`, { done: true, greedy: g });
    return wrapMsgs(F);
  }

  A.panels['d04-knapsack'] = function (root) {
    const { left, side } = shell(root, 395);
    const top = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'instance', title: 'instance' });
    Object.entries(KS_SETS).forEach(([k, s]) => pick.appendChild(A.el('option', { value: k }, s.label)));
    top.append(pick);
    const items = A.el('div'), mt = A.el('div'), info = A.el('div', { style: 'margin-top:.1rem' });
    left.append(top, items, mt, info);
    const c1 = A.el('div'), c2 = A.el('div');
    side.append(c1, c2);
    let S = KS_SETS.main;
    const st = new A.Stepper(root, {
      delay: 900,
      render: (f) => {
        const n = f.n, W = f.W, S = f.S;
        // items table (one column per item)
        const fmt = (x) => (Number.isInteger(x) ? String(x) : x.toFixed(2));
        const icls = (t) => {
          if (f.phase === 'fill' && f.ci === t) return 'cur';
          if (f.chosen.includes(t)) return 'path';
          if (f.phase === 'trace' && f.ci === t) return 'cur';
          return '';
        };
        const ir = [[{ th: true, v: 'item i' }].concat(S.w.map((_, t) => ({ th: true, v: t + 1 })))];
        ir.push([{ th: true, v: `w${sub('i')}` }].concat(S.w.map((x, t) => ({ v: x, cls: icls(t + 1) }))));
        ir.push([{ th: true, v: `v${sub('i')}` }].concat(S.v.map((x, t) => ({ v: x, cls: icls(t + 1) }))));
        ir.push([{ th: true, v: `v${sub('i')}/w${sub('i')}` }].concat(S.v.map((x, t) => ({ v: fmt(x / S.w[t]), cls: icls(t + 1) }))));
        if (f.done) ir.push([{ th: true, v: 'greedy' }].concat(S.w.map((_, t) => ({ v: f.greedy.take.includes(t + 1) ? '✓' : '', style: 'color:var(--accent);font-weight:700' }))));
        items.innerHTML = table(ir, '.68em', 1.15);
        // M table
        const on = (list, i, x) => list.some((y) => y[0] === i && y[1] === x);
        const mr = [[{ th: true, v: 'i \\ c' }].concat(Array.from({ length: W + 1 }, (_, x) => ({ th: true, v: x, style: f.cur && f.cur[1] === x && f.phase === 'fill' ? HL : '' })))];
        for (let i = 0; i <= n; i++) {
          const row = [{ th: true, v: i, style: f.cur && f.cur[0] === i ? HL : '' }];
          for (let x = 0; x <= W; x++) {
            const c = { v: f.M[i][x] };
            if (f.phase === 'trace' && on(f.path, i, x)) c.cls = 'path';
            if (f.cur && f.cur[0] === i && f.cur[1] === x) c.cls = 'cur';
            else if (on(f.deps, i, x)) c.cls = 'dep';
            row.push(c);
          }
          mr.push(row);
        }
        mt.innerHTML = table(mr, '.68em', 1.15);
        info.innerHTML = f.phase === 'fill'
          ? `<span class="pill${f.M[n][W] !== null ? ' ok' : ''}">M[${n}, ${W}] = ${f.M[n][W] === null ? '?' : f.M[n][W]}</span>`
          : `<span class="pill${f.done ? ' ok' : ' on'}">printed: ${f.chosen.join(' ') || '–'}</span><span class="pill">W left = ${f.capAfter !== undefined ? f.capAfter : f.cap}</span>` +
            (f.done ? `<span class="pill">greedy: ${f.greedy.val}</span>` : '');
        code(c1, KS_CODE, f.proc === 'main' ? f.line : undefined);
        code(c2, KSP_CODE, f.proc === 'print' ? f.line : undefined);
      },
    });
    root._st = st;
    const run = () => st.load(ksFrames(S));
    pick.onchange = () => { S = KS_SETS[pick.value]; run(); };
    run();
  };
})();
