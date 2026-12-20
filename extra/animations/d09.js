/* D09 Amortized analysis (CLRS 4e Chapter 16):
   d09-counter: INCREMENT(A, k) on an 8-bit counter (16.1, Figure 16.2), with the
   potential Φ(D_i) = b_i = number of 1-bits (16.3): c_i = t_i + 1 (t_i bits reset),
   ΔΦ ≤ 1 − t_i, ĉ_i = c_i + ΔΦ ≤ 2, and Σ c_i = Σ ĉ_i − Φ(D_n) + Φ(D_0) ≤ 2n − b_n + b_0.
   Presets: 0 → 16 (Figure 16.2), start 10110111 (b_0 = 6, Φ(D_0) ≠ 0), and
   start 11111010, which wraps around 11111111 → 00000000 (loop ends with i = k).
   d09-table: TABLE-INSERT with doubling (16.4.1, Figures 16.3 and 16.4) for 17
   insertions (sizes 1, 2, 4, 8, 16, 32), Φ(T) = 2(T.num − T.size/2) (16.4),
   c_i = i when i − 1 is a power of 2, else 1; ĉ_1 = 2 and ĉ_i = 3 for i ≥ 2;
   and a variant that is NOT in CLRS: the table starts with 4 slots and grows by 4
   slots (32 insertions), whose total cost is Θ(n²). */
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
  const wrapMsgs = (F) => { F.forEach((f) => (f.msg = `<span>${f.msg}</span>`)); return F; };
  const legendHtml = (items) => items.map(([sw, t]) => `<span>${sw}${t}</span>`).join('');
  const box = (fill, stroke) => `<i style="background:${fill};border-color:${stroke || '#888'}"></i>`;
  const bar = (col, dash) => `<i style="background:transparent;border:0;border-top:3px ${dash ? 'dashed' : 'solid'} ${col};height:0;width:1em;vertical-align:3px"></i>`;
  const sub = (t) => `<sub style="font-size:.75em;line-height:0">${t}</sub>`;
  const sgn = (x) => (x < 0 ? '−' + (-x) : x > 0 ? '+' + x : '0');
  const neg = (x) => (x < 0 ? '−' + (-x) : String(x));
  const BLUE = '#aed6f1', TAN = '#fdebd0', YEL = '#f9e79f';

  /* ======================= INCREMENT (CLRS 16.1 / 16.3) ======================= */
  // verbatim CLRS 4e p. 451
  const INC_CODE = [
    'INCREMENT(A, k)',
    '  i = 0',
    '  while i < k and A[i] == 1',
    '      A[i] = 0',
    '      i = i + 1',
    '  if i < k',
    '      A[i] = 1',
  ];
  const K = 8;
  const CNT = {
    zero: { key: 'zero', start: 0, n: 16 },
    nz: { key: 'nz', start: 0b10110111, n: 16 },
    wrap: { key: 'wrap', start: 0b11111010, n: 16 },
  };
  const bitsOf = (x) => Array.from({ length: K }, (_, i) => (x >> i) & 1);   // A[0..k-1]
  const ones = (a) => a.reduce((s, b) => s + b, 0);
  const valOf = (a) => a.reduce((s, b, i) => s + (b << i), 0);
  const bstr = (a) => a.slice().reverse().join('');

  function counterFrames(P) {
    const F = [], n = P.n;
    let bits = bitsOf(P.start);
    const b0 = ones(bits);
    const rows = [{ v: P.start, A: bits.slice(), c: null, tot: 0, phi: b0, ch: null, flip: [] }];
    let tot = 0, am = 0;
    const snap = (o) => F.push(Object.assign({ P, n, b0, rows: rows.map((r) => Object.assign({}, r, { flip: r.flip.slice() })), j: rows.length - 1,
      bits: bits.slice(), ptr: null, reset: [], set: null, line: [], tot, am, cur: null }, o));
    snap({ line: 0, msg: P.key === 'zero' ? 'An 8-bit counter A[0 : 7] starting at 0 (Figure 16.2). Potential Φ(D) = number of 1-bits, so Φ(D_0) = 0. Each INCREMENT costs 1 per bit flipped.'.replace('D_0', 'D' + sub(0))
      : `The counter starts at ${bstr(bits)} = ${P.start}, so Φ(D${sub(0)}) = b${sub(0)} = ${b0} ≠ 0. CLRS 16.3: Σ c${sub('i')} ≤ 2n − b${sub('n')} + b${sub(0)} for any start value.` });
    for (let j = 1; j <= n; j++) {
      const old = bits.slice(), phiOld = ones(old);
      let i = 0;
      const reset = [];
      while (i < K && bits[i] === 1) { bits[i] = 0; reset.push(i); i++; }
      const t = reset.length;
      const flip = reset.concat(i < K ? [i] : []);
      rows[j - 1].flip = flip;   // Figure 16.2 shades the bits that flip to reach the next value
      snap({ j: j - 1, ptr: i, reset, line: t ? [1, 2, 3, 4] : [1, 2], phase: 'loop',
        msg: `INCREMENT #${j} on ${bstr(old)}: ` + (t ? `lines 2–4 reset the ${t} low-order 1-bit${t > 1 ? 's' : ''} A[0${t > 1 ? ' : ' + (t - 1) : ''}] to 0 (t${sub(j)} = ${t}) and stop at i = ${i}${i < K ? `, where A[${i}] = 0` : ' = k'}.`
          : `A[0] = 0, so the while test fails at once: no bit is reset (t${sub(j)} = 0), i = 0.`) });
      let set = null;
      if (i < K) { bits[i] = 1; set = i; }
      const c = t + (set === null ? 0 : 1), phi = ones(bits), dphi = phi - phiOld, ch = c + dphi;
      tot += c; am += ch;
      rows.push({ v: valOf(bits), A: bits.slice(), c, tot, phi, ch, flip: [] });
      const bound = 2 * j - phi + b0;
      snap({ ptr: i, reset, set, line: set === null ? [5] : [5, 6], phase: 'set', cur: { t, c, phiOld, phi, dphi, ch },
        msg: (set === null ? `i = k: the counter overflowed, line 6 is skipped and all ${K} bits are 0. c${sub(j)} = t${sub(j)} = ${c}, ΔΦ = ${neg(dphi)}, ĉ${sub(j)} = ${ch}.`
          : `Line 6 sets A[${i}] = 1: value ${valOf(bits)}. c${sub(j)} = ${t} + 1 = ${c}, ΔΦ = 1 − ${t} = ${neg(dphi)}, ĉ${sub(j)} = ${c} ${dphi < 0 ? '−' : '+'} ${Math.abs(dphi)} = ${ch} ≤ 2.`) +
          ` Total ${tot} ${tot <= 2 * j ? '≤' : '>'} 2n = ${2 * j}; bound 2n − b${sub('n')} + b${sub(0)} = ${bound}.` });
    }
    const phin = ones(bits);
    snap({ line: [], phase: 'done', done: true,
      msg: `${n} INCREMENTs: Σ c${sub('i')} = ${tot} = Σ ĉ${sub('i')} − Φ(D${sub('n')}) + Φ(D${sub(0)}) = ${am} − ${phin} + ${b0}` +
        (P.key === 'zero' ? `, less than 2n = ${2 * n} (Figure 16.2).` : ` ≤ 2n − b${sub('n')} + b${sub(0)} = ${2 * n - phin + b0}${tot > 2 * n ? `: more than 2n = ${2 * n}, because Φ(D${sub(0)}) = ${b0} > 0` : ''}.`) });
    return wrapMsgs(F);
  }

  A.panels['d09-counter'] = function (root) {
    root.style.minHeight = '441px';
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 300px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'Figure 16.2 (0 to 16), a nonzero start value, or a start value that wraps around' });
    pick.append(A.el('option', { value: 'zero' }, 'Fig. 16.2: 0 → 16'), A.el('option', { value: 'nz' }, 'start 10110111'), A.el('option', { value: 'wrap' }, 'wrap-around'));
    const tBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.78em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, tBox);
    const tbox = A.el('div', { style: 'margin-top:.2rem' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.5rem' });
    keyBox.innerHTML = legendHtml([[box(BLUE, '#2874a6'), 'bits that flip to reach the next value'], [box(YEL, '#d4ac0d'), 'current'],
      ['', 'Φ = number of 1s']]);
    left.append(inp, tbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.45rem' });
    const codeBox = A.el('div');
    const bitCard = A.el('div', { class: 'card', style: 'padding:.3rem .45rem' });
    const potCard = A.el('div', { class: 'card', style: `padding:.3rem .5rem;${MONO};font-size:.76em;line-height:1.4` });
    side.append(codeBox, bitCard, potCard);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        A.codeView(codeBox, INC_CODE, f.line);
        // Figure 16.2-style table: all rows, future rows blank
        const tb = A.el('table', { class: 'tbl', style: 'font-size:.67em;margin:.1rem auto' });
        const cell = (tag, txt, st2, attrs) => { const c = A.el(tag, attrs, txt); c.style.cssText = 'padding:0 .3rem;line-height:1.17;min-width:1.5em;' + (st2 || ''); return c; };
        const h = A.el('tr');
        [['i', ''], ['value', ''], ...Array.from({ length: K }, (_, q) => [`A[${K - 1 - q}]`, 'font-size:.82em;padding:0 .12rem']), ['c' + sub('i'), ''], ['Σc', ''], ['Φ', ''], ['ĉ' + sub('i'), '']].forEach(([t, s]) => h.appendChild(cell('th', t, s)));
        tb.appendChild(h);
        for (let r = 0; r <= f.n; r++) {
          const row = f.rows[r], tr = A.el('tr', { 'data-row': r });
          const isCur = r === f.j && !f.done;
          tr.appendChild(cell('th', String(r)));
          if (!row) {
            for (let q = 0; q < K + 6 - 1; q++) tr.appendChild(cell('td', '', '', { class: 'empty' }));
          } else {
            tr.appendChild(cell('td', String(row.v), isCur ? 'font-weight:700' : '', { class: isCur ? 'cur' : '' }));
            for (let q = K - 1; q >= 0; q--) {
              const fl = row.flip.includes(q);
              tr.appendChild(cell('td', String(row.A[q]), fl ? 'font-weight:700' : row.A[q] ? '' : 'color:#9a9488', { class: fl ? 'dep' : '' }));
            }
            const curC = isCur && r > 0 && f.phase === 'set';
            [[row.c, ''], [row.tot, ''], [row.phi, ''], [row.ch, '']].forEach(([v]) => tr.appendChild(cell('td', v === null ? '' : String(v), '', { class: curC ? 'cur' : '' })));
          }
          tb.appendChild(tr);
        }
        tbox.replaceChildren(tb);
        tBox.innerHTML = `n = <b>${f.j}</b> &nbsp;Σc = <b>${f.tot}</b> ${f.tot <= 2 * f.j ? '≤' : '>'} 2n = ${2 * f.j}`;
        // the counter itself, with the loop index i
        let hb = `<div class="title" style="margin-bottom:.15rem">counter A, k = ${K}${f.ptr !== null ? ` <span style="color:var(--accent);margin-left:.4rem">i = ${f.ptr}</span>` : ''}</div>`;
        hb += `<div style="display:flex;justify-content:center;gap:3px;${MONO}">`;
        for (let q = K - 1; q >= 0; q--) {
          const rs = f.reset.includes(q), se = f.set === q;
          const bg = se ? BLUE : rs ? BLUE : '#fff', bd = se || rs ? '#2874a6' : '#c9c2b3';
          hb += `<div style="display:flex;flex-direction:column;align-items:center;width:30px" data-bit="${q}" data-v="${f.bits[q]}">` +
            `<div style="width:28px;height:26px;display:flex;align-items:center;justify-content:center;font-weight:700;font-size:1em;background:${bg};border:2px solid ${bd};border-radius:4px">${f.bits[q]}</div>` +
            `<div style="font-size:.62em;height:1.3em;${f.ptr === q ? 'color:var(--accent);font-weight:700' : 'color:var(--muted)'}">${f.ptr === q ? '▲ i' : `A[${q}]`}</div></div>`;
        }
        hb += '</div>';
        bitCard.innerHTML = hb;
        // potential bookkeeping
        const c = f.cur;
        const j = f.j, b0 = f.b0;
        let pc = '';
        if (c) {
          pc += `<div>c${sub(j)} = t${sub(j)}${f.set === null ? '' : ' + 1'} = <b>${c.c}</b></div>` +
            `<div>Φ: ${c.phiOld} → ${c.phi}, ΔΦ = <b>${neg(c.dphi)}</b></div>` +
            `<div>ĉ${sub(j)} = c${sub(j)} + ΔΦ = <b style="color:var(--accent3)">${c.ch}</b> ≤ 2</div>`;
        } else if (f.phase === 'loop') {
          pc += `<div>t${sub(j + 1)} = ${f.reset.length} bit${f.reset.length === 1 ? '' : 's'} reset so far</div><div>Φ = ${ones(f.bits)} (was ${f.rows[j].phi})</div><div style="color:var(--muted)">${f.ptr < K ? 'line 6 still to come' : 'i = k: line 6 will be skipped'}</div>`;
        } else {
          pc += `<div>Φ(D${sub(0)}) = b${sub(0)} = ${b0}</div><div>ĉ${sub('i')} = c${sub('i')} + Φ(D${sub('i')}) − Φ(D${sub('i−1')})</div><div style="color:var(--muted)">Σc${sub('i')} = Σĉ${sub('i')} − Φ(D${sub('n')}) + Φ(D${sub(0)})</div>`;
        }
        const bn = f.rows[j].phi;
        pc += `<div style="border-top:1px solid var(--card-border);margin-top:.15rem;padding-top:.1rem">Σc = ${f.tot} ≤ 2n − b${sub('n')} + b${sub(0)} = ${2 * j - bn + b0}</div>`;
        potCard.innerHTML = pc;
      },
    });
    const run = (k) => st.load(counterFrames(CNT[k]));
    pick.onchange = () => run(pick.value);
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run('zero');
  };

  /* ======================= TABLE-INSERT (CLRS 16.4.1) ======================= */
  // verbatim CLRS 4e p. 462
  const TI_CODE = [
    'TABLE-INSERT(T, x)',
    '  if T.size == 0',
    '      allocate T.table with 1 slot',
    '      T.size = 1',
    '  if T.num == T.size',
    '      allocate new-table with 2 · T.size slots',
    '      insert all items in T.table into new-table',
    '      free T.table',
    '      T.table = new-table',
    '      T.size = 2 · T.size',
    '  insert x into T.table',
    '  T.num = T.num + 1',
  ];
  // the variant (not in CLRS): lines 2, 3, 5 and 9 changed, marked with *
  const TI4_CODE = TI_CODE.map((l, k) => (k === 2 ? '      allocate T.table with 4 slots  *' : k === 3 ? '      T.size = 4  *'
    : k === 5 ? '      allocate new-table with T.size + 4 slots  *' : k === 9 ? '      T.size = T.size + 4  *' : l));
  const TBL = {
    dbl: { key: 'dbl', n: 17, first: 1, grow: (s) => 2 * s },
    add4: { key: 'add4', n: 32, first: 4, grow: (s) => s + 4 },
  };
  function tableFrames(P) {
    const F = [], n = P.n, dbl = P.key === 'dbl';
    let size = 0, num = 0, items = [], nt = null, tot = 0, phiPrev = 0;
    const c = [], phi = [], ch = [], tots = [];
    const snap = (o) => F.push(Object.assign({ P, n, dbl, size, num, items: items.slice(), nt: nt && { size: nt.size, items: nt.items.slice() },
      c: c.slice(), phi: phi.slice(), ch: ch.slice(), tots: tots.slice(), tot, i: c.length, line: [], copy: false, fresh: null, freed: false, cur: null }, o));
    snap({ line: 0, msg: dbl ? `${n} TABLE-INSERTs into an empty table (T.num = T.size = 0). Cost 1 per elementary insertion (lines 6 and 10). Φ(T) = 2·T.num − T.size (16.4) starts at 0.`
      : `Not CLRS: a table that starts with 4 slots and grows by only 4 slots when full (lines 2, 3, 5, 9 changed, marked *). ${n} insertions.` });
    for (let i = 1; i <= n; i++) {
      const x = 'x' + i;
      let ci = 1, first = false, exp = false;
      if (size === 0) {
        size = P.first; first = true;
        snap({ i: i - 1, line: [1, 2, 3], msg: `TABLE-INSERT(T, ${x}): T.size = 0, so lines 2–3 allocate a table with ${size} slot${size > 1 ? 's' : ''}.` });
      }
      if (num === size) {
        exp = true;
        const ns = P.grow(size);
        nt = { size: ns, items: [] };
        snap({ i: i - 1, line: [1, 4, 5], msg: `TABLE-INSERT(T, ${x}): the table is full (T.num = T.size = ${size}), so line 5 allocates new-table with ${dbl ? `2 · ${size}` : `${size} + 4`} = ${ns} slots.` });
        nt.items = items.slice();
        snap({ i: i - 1, line: [6], copy: true, msg: `Line 6 inserts all ${num} items into new-table: ${num} elementary insertions.${dbl ? ` Φ had built up to T.size = ${phiPrev}, enough to pay for them.` : ''}` });
        ci += num;
        items = nt.items; size = ns; nt = null;
        snap({ i: i - 1, line: [7, 8, 9], freed: true, msg: `Lines 7–9: free the old table, T.table = new-table, T.size = ${size}. The load factor is now ${num}/${size}${dbl ? ' = 1/2, so Φ = 0' : ''}.` });
      }
      items.push(x); num++;
      const ph = 2 * num - size, d = ph - phiPrev;
      c.push(ci); phi.push(ph); ch.push(ci + d); tot += ci; tots.push(tot);
      const lines = first ? [4, 10, 11] : exp ? [10, 11] : [1, 4, 10, 11];
      let msg = `${first || exp ? '' : `TABLE-INSERT(T, ${x}): room left (T.num = ${num - 1} < T.size = ${size}), so `}lines 10–11 insert ${x}: c${sub(i)} = ${ci}${exp ? ` = 1 + ${ci - 1} copies` : ''}.`;
      if (dbl) msg += ` Φ${sub(i)} = 2·${num} − ${size} = ${ph}, ĉ${sub(i)} = ${ci} ${d < 0 ? '−' : '+'} ${Math.abs(d)} = ${ci + d}${i === 1 ? ' (only 2 here: Φ goes 0 → 1)' : ''}.`;
      msg += ` Σc = ${tot} ${tot <= 3 * i ? '≤' : '>'} 3i = ${3 * i}.`;
      snap({ line: lines, fresh: x, cur: { ci, ph, d }, msg });
      phiPrev = ph;
    }
    snap({ line: [], done: true, msg: dbl ? `${n} insertions: Σc${sub('i')} = ${tot} ≤ n + Σ 2${'<sup style="font-size:.75em;line-height:0">j</sup>'} < 3n = ${3 * n}. Every ĉ${sub('i')} ≤ 3 and Φ ≥ 0, so the amortized cost per TABLE-INSERT is O(1).`
      : `${n} insertions: Σc${sub('i')} = ${tot} > 3n = ${3 * n}; copies 4 + 8 + … + ${n - 4} = ${tot - n}. Growing by a constant makes the total Θ(n²), so the average cost grows like n/8.` });
    return wrapMsgs(F);
  }

  function drawSlots(svg, f, W) {
    const PER = 16, CW = 18, CH = 18, GAP = 2, X0 = (W - (PER * (CW + GAP) - GAP)) / 2;
    const table = (y0, size, items, label, mode) => {
      svg.appendChild(sv('text', { x: X0, y: y0 - 4, style: `${MONO};font-size:10px;font-weight:700;fill:${mode === 'freed' ? '#b3b6b7' : 'var(--accent2)'}` }, label));
      for (let k = 0; k < size; k++) {
        const x = X0 + (k % PER) * (CW + GAP), y = y0 + Math.floor(k / PER) * (CH + GAP);
        const it = items[k];
        let fill = '#fff', stroke = '#c9c2b3';
        if (it) { fill = TAN; stroke = '#c39b77'; }
        if (it && mode === 'copy') { fill = YEL; stroke = '#d4ac0d'; }
        if (it && mode === 'src') { fill = YEL; stroke = '#d4ac0d'; }
        if (it && it === f.fresh) { fill = BLUE; stroke = '#2874a6'; }
        const g = sv('g', { class: 'slot', 'data-t': label, 'data-k': k, 'data-item': it || '' });
        g.appendChild(sv('rect', { x, y, width: CW, height: CH, rx: 3, style: `fill:${fill};stroke:${stroke};stroke-width:1.4;${mode === 'freed' ? 'opacity:.35' : ''}` }));
        if (it) g.appendChild(sv('text', { x: x + CW / 2, y: y + CH / 2 + 3.5, style: `${MONO};font-size:9px;font-weight:700;text-anchor:middle;fill:var(--ink)` }, it.slice(1)));
        svg.appendChild(g);
      }
    };
    if (!f.size) {
      svg.appendChild(sv('text', { x: W / 2, y: 40, style: `${MONO};font-size:11px;text-anchor:middle;fill:var(--muted)` }, 'T.size = 0: no table allocated yet'));
      return;
    }
    const rowsOld = Math.ceil(f.size / PER);
    table(14, f.size, f.items, `T.table  (size ${f.size}, num ${f.num})`, f.copy ? 'src' : f.nt ? 'old' : '');
    if (f.nt) {
      const y1 = 14 + rowsOld * (CH + GAP) + 16;
      table(y1, f.nt.size, f.nt.items, `new-table  (size ${f.nt.size})${f.copy ? '  ← copies' : ''}`, f.copy ? 'copy' : '');
    }
  }

  function drawCharts(svg, f, W, H) {
    const n = f.n, dbl = f.dbl;
    const pad = { l: 24, r: 6, t: 21, b: 16 }, gap = 26, cw = (W - gap) / 2;
    const ymaxL = dbl ? Math.max(...[17, 16]) : n - 3;
    const totN = dbl ? 48 : n + (n / 4 - 1) * (n / 4) / 2 * 4;   // final totals (17 doubling: 48; 32 add-4: 144)
    const ymaxR = Math.max(totN, 3 * n);
    const axes = (x0, title, ymax) => {
      const x1 = x0 + cw, y0 = H - pad.b, yt = pad.t;
      svg.appendChild(sv('path', { d: `M${x0 + pad.l},${yt} L${x0 + pad.l},${y0} L${x1 - pad.r},${y0}`, style: 'stroke:#9a9488;stroke-width:1;fill:none' }));
      const tt = sv('text', { x: x0 + 2, y: yt - 10, class: 'ctitle', style: `${MONO};font-size:9.5px;font-weight:700;fill:var(--accent2)` });
      title.split(/(_i)/).forEach((part) => tt.appendChild(part === '_i' ? sv('tspan', { dy: 2.5, style: 'font-size:7.5px' }, 'i') : sv('tspan', { dy: tt.childNodes.length && tt.lastChild.textContent === 'i' && tt.lastChild.getAttribute('dy') === '2.5' ? -2.5 : 0 }, part)));
      svg.appendChild(tt);
      svg.appendChild(sv('text', { x: x0 + pad.l - 3, y: yt + 3, style: `${MONO};font-size:8px;text-anchor:end;fill:var(--muted)` }, String(ymax)));
      svg.appendChild(sv('text', { x: x0 + pad.l - 3, y: y0 + 3, style: `${MONO};font-size:8px;text-anchor:end;fill:var(--muted)` }, '0'));
      svg.appendChild(sv('text', { x: x1 - pad.r, y: y0 + 11, style: `${MONO};font-size:8px;text-anchor:end;fill:var(--muted)` }, `i = ${n}`));
      return { XR: (i) => x0 + pad.l + i * (cw - pad.l - pad.r) / n, X: (i) => x0 + pad.l + (i - 0.5) * (cw - pad.l - pad.r) / n, Y: (v) => y0 - v * (y0 - yt) / ymax, bw: (cw - pad.l - pad.r) / n };
    };
    const L = axes(0, dbl ? 'c_i (bars), Φ_i (red)' : 'c_i (bars)', ymaxL);
    f.c.forEach((v, k) => {
      const i = k + 1, cur = i === f.i && f.cur;
      svg.appendChild(sv('rect', { x: L.X(i) - L.bw * 0.38, y: L.Y(v), width: L.bw * 0.76, height: L.Y(0) - L.Y(v), class: 'cbar', 'data-i': i, 'data-c': v,
        style: `fill:${cur ? BLUE : v > 1 ? '#f5b7b1' : '#d6dbdf'};stroke:${cur ? '#2874a6' : v > 1 ? 'var(--accent)' : '#aab2b9'};stroke-width:1` }));
    });
    if (dbl && f.phi.length) {
      const pts = [[0.5, 0]].concat(f.phi.map((v, k) => [k + 1, v]));
      svg.appendChild(sv('path', { d: pts.map(([i, v], q) => `${q ? 'L' : 'M'}${L.X(i)},${L.Y(v)}`).join(' '), style: 'stroke:var(--accent);stroke-width:1.6;fill:none' }));
      f.phi.forEach((v, k) => svg.appendChild(sv('circle', { cx: L.X(k + 1), cy: L.Y(v), r: 1.8, style: 'fill:var(--accent)' })));
    }
    const R = axes(cw + gap, 'Σc_i (blue) vs 3i (dashed)', ymaxR);
    svg.appendChild(sv('path', { d: `M${R.XR(0)},${R.Y(0)} L${R.XR(n)},${R.Y(3 * n)}`, style: 'stroke:var(--accent3);stroke-width:1.4;stroke-dasharray:4 3;fill:none' }));
    if (f.tots.length) {
      const pts = [[0, 0]].concat(f.tots.map((v, k) => [k + 1, v]));
      svg.appendChild(sv('path', { d: pts.map(([i, v], q) => `${q ? 'L' : 'M'}${R.XR(i)},${R.Y(v)}`).join(' '), class: 'totline', style: 'stroke:#2874a6;stroke-width:2;fill:none' }));
      const last = f.tots.length;
      svg.appendChild(sv('circle', { cx: R.XR(last), cy: R.Y(f.tots[last - 1]), r: 2.6, style: 'fill:#2874a6' }));
    }
  }

  A.panels['d09-table'] = function (root) {
    root.style.minHeight = '420px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 372px;gap:.65rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS doubling (Figures 16.3 and 16.4), or a table that grows by 4 slots (not in CLRS)' });
    pick.append(A.el('option', { value: 'dbl' }, 'doubling (CLRS)'), A.el('option', { value: 'add4' }, 'not CLRS: grow by 4'));
    const sBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.78em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, sBox);
    const slotBox = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;background:transparent;border:0' });
    const chartBox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;background:#fffdf7' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.2rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[box(TAN, '#c39b77'), 'item'], [box(BLUE, '#2874a6'), 'inserted'], [box(YEL, '#d4ac0d'), 'copied'],
      [box('#f5b7b1', '#c0392b'), 'c' + sub('i') + ' > 1']]);
    left.append(inp, slotBox, chartBox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.4rem' });
    const codeBox = A.el('div', { style: 'font-size:.96em' });
    const card = A.el('div', { class: 'card', style: `padding:.3rem .5rem;${MONO};font-size:.76em;line-height:1.45` });
    side.append(codeBox, card);
    lay.append(left, side);
    root.appendChild(lay);
    const W = 330;
    const st = new A.Stepper(root, {
      delay: 900,
      render: (f) => {
        A.codeView(codeBox, f.dbl ? TI_CODE : TI4_CODE, f.line);
        const s1 = sv('svg', { viewBox: `0 0 ${W} 116`, preserveAspectRatio: 'xMidYMid meet' });
        drawSlots(s1, f, W);
        slotBox.replaceChildren(s1);
        const s2 = sv('svg', { viewBox: `0 0 ${W} 112`, preserveAspectRatio: 'xMidYMid meet' });
        drawCharts(s2, f, W, 112);
        chartBox.replaceChildren(s2);
        sBox.innerHTML = `num <b>${f.num}</b> size <b>${f.size}</b>`;
        const i = f.i, cu = f.cur;
        let h = '';
        if (f.dbl) {
          const php = i > 1 ? f.phi[i - 2] : 0;
          if (cu) h += `<div>c${sub(i)} = <b>${cu.ci}</b>${cu.ci > 1 ? ` (${cu.ci - 1} copies + 1)` : ''}</div><div>Φ${sub(i)} = 2·${f.num} − ${f.size} = <b>${cu.ph}</b> (was ${php})</div>` +
            `<div>ĉ${sub(i)} = c${sub(i)} + ΔΦ = ${cu.ci} ${cu.d < 0 ? '−' : '+'} ${Math.abs(cu.d)} = <b style="color:var(--accent3)">${cu.ci + cu.d}</b></div>`;
          else h += `<div>Φ = ${f.num ? `2·T.num − T.size = <b>${2 * f.num - f.size}</b>` : '<b>0</b> (no items yet)'}</div><div style="color:var(--muted)">${f.size && f.num === f.size ? 'full: Φ = T.size pays for' : f.nt || f.freed ? `${f.num} items move${f.freed ? 'd' : ''}` : 'ĉ = c + ΔΦ'}</div><div style="color:var(--muted)">${f.size && f.num === f.size ? 'the T.size copies' : '&nbsp;'}</div>`;
        } else {
          if (cu) h += `<div>c${sub(i)} = <b>${cu.ci}</b>${cu.ci > 1 ? ` (${cu.ci - 1} copies + 1)` : ''}</div>`;
          else h += `<div style="color:var(--muted)">${f.nt || f.freed ? `${f.num} items move${f.freed ? 'd' : ''}` : f.size && f.num === f.size ? 'full: every item must move' : 'expand every 4 inserts'}</div>`;
          h += `<div>average Σc/i = <b>${i ? (f.tot / i).toFixed(2) : '–'}</b></div><div style="color:var(--muted)">Φ = 2·num − size is no potential here</div>`;
        }
        h += `<div style="border-top:1px solid var(--card-border);margin-top:.15rem;padding-top:.1rem">Σc = ${f.tot} ${f.tot <= 3 * i ? '≤' : '>'} 3i = ${3 * i}</div>`;
        card.innerHTML = h;
      },
    });
    const run = (k) => st.load(tableFrames(TBL[k]));
    pick.onchange = () => run(pick.value);
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run('dbl');
  };
})();
