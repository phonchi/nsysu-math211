/* D11 NP-completeness and approximation (CLRS 4e Chapters 34-35):
   d11-reduction: what A ≤_P B means (Figures 34.4 / 34.5): an instance α = ⟨G, k⟩ of
   CLIQUE goes through the reduction F (complement graph, Theorem 34.12) to
   β = ⟨Ḡ, |V| − k⟩, a decider for VERTEX-COVER answers, and the answer is copied
   back. Presets: Figure 34.15 (k = 4, yes), Figure 34.15 without the edge (u, x)
   (k = 4, no), random graphs on 5-6 vertices (k = ω or ω + 1), brute force on both sides.
   d11-clique: the 3-CNF-SAT → CLIQUE construction of Theorem 34.11 on the formula of
   Figure 34.14 (assignment → clique), a second formula (clique → assignment) and
   random 3-CNF formulas with 3 clauses over x1, x2, x3 (truth table by brute force).
   d11-vertex-cover: APPROX-VERTEX-COVER (35.1) on Figure 35.1, choosing (b, c), (e, f),
   (d, g) as the figure does, then the optimal cover {b, d, e} and Theorem 35.1's
   bound |C| = 2|A| ≤ 2|C*|; random graphs with a random edge order.
   Data read off the 4e figure PNGs:
   Fig. 34.15(a) uv ux uy uz vx vy wy wz xy xz; (b) uw vw vz wx yz; clique {u, v, x, y}.
   Fig. 34.14 C1 = (x1 ∨ ¬x2 ∨ ¬x3), C2 = (¬x1 ∨ x2 ∨ x3), C3 = (x1 ∨ x2 ∨ x3): 21 edges.
   Fig. 35.1 ab bc cd ce de df dg ef; picks (b, c), (e, f), (d, g); optimum {b, d, e}. */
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
  const legendHtml = (items) => items.map(([sw, t]) => `<span>${sw}${t}</span>`).join('');
  const dot = (fill, stroke) => `<i style="background:${fill};border-color:${stroke || '#888'};border-radius:50%"></i>`;
  const bar = (col, dash) => `<i style="background:transparent;border:0;border-top:3px ${dash ? 'dashed' : 'solid'} ${col};height:0;width:1em;vertical-align:3px"></i>`;
  const SUB = (t) => `<sub style="font-size:.75em;line-height:0">${t}</sub>`;
  const BLUE = '#aed6f1', BLUE_S = '#2e86c1', TAN = '#fdebd0', TAN_S = '#e67e22', ORANGE = '#e67e22', OKC = '#1e8449';
  const ekey = (u, v) => (u < v ? u + '-' + v : v + '-' + u);
  const setStr = (S) => '{' + S.join(', ') + '}';
  const eStr = (k) => '(' + k.split('-').join(', ') + ')';
  // all r-subsets of the array a, in lexicographic order
  function subsets(a, r) {
    const out = [], cur = [];
    (function rec(i) {
      if (cur.length === r) { out.push(cur.slice()); return; }
      for (let j = i; j < a.length; j++) { cur.push(a[j]); rec(j + 1); cur.pop(); }
    })(0);
    return out;
  }
  function binom(n, r) { let x = 1; for (let i = 1; i <= r; i++) x = x * (n - r + i) / i; return Math.round(x); }

  /* ---------------- undirected graph drawing ----------------
     G: {V, pos:{id:[x,y]}, r}
     S: {E:[[u, v, kind]], fill:{id}, stroke:{id}, ring:{id:colour}, lab:{id:fn(textEl)}, data:{id:{...}}, tag:[[x, y, text]]} */
  const UST = {
    base: { s: '#7f8c8d', w: 1.7 },
    faint: { s: '#d5d8dc', w: 1.5 },
    gone: { s: '#c8ccce', w: 1.6, d: '4 3' },
    pick: { s: ORANGE, w: 5 },
    A: { s: BLUE_S, w: 4.5 },
    hot: { s: 'var(--warn)', w: 3.5, d: '6 4' },
    cut: { s: 'var(--accent)', w: 2.6, d: '5 3' },
    bad: { s: 'var(--accent)', w: 3.4, d: '5 3' },
    ok: { s: 'var(--accent3)', w: 3.4 },
    clq: { s: BLUE_S, w: 4 },
    non: { s: '#8e44ad', w: 2, d: '3 4' },
    add: { s: ORANGE, w: 3.4 },
  };
  function drawUG(svg, G, S) {
    const R = G.r || 13;
    const low = [], high = [];
    S.E.forEach(([u, v, kind]) => {
      kind = kind || 'base';
      const st = UST[kind], a = G.pos[u], b = G.pos[v];
      const dx = b[0] - a[0], dy = b[1] - a[1], L = Math.hypot(dx, dy) || 1;
      const x1 = a[0] + dx / L * R, y1 = a[1] + dy / L * R, x2 = b[0] - dx / L * R, y2 = b[1] - dy / L * R;
      const p = sv('path', { d: `M${x1},${y1} L${x2},${y2}`, class: 'g-edge', 'data-key': ekey(u, v), 'data-cls': kind,
        style: `stroke:${st.s};stroke-width:${st.w};${st.d ? `stroke-dasharray:${st.d};` : ''}fill:none;stroke-linecap:round` });
      (kind === 'base' || kind === 'faint' || kind === 'gone' || kind === 'non' ? low : high).push(p);
    });
    low.concat(high).forEach((p) => svg.appendChild(p));
    (S.tag || []).forEach(([x, y, t, anchor]) => svg.appendChild(sv('text', { x, y, class: 'tag',
      style: `${MONO};font-size:11px;font-weight:700;fill:var(--accent2);text-anchor:${anchor || 'middle'}` }, t)));
    G.V.forEach((id) => {
      const [x, y] = G.pos[id];
      const g = sv('g', { class: 'vtx', transform: `translate(${x},${y})`, 'data-id': id });
      const dat = S.data && S.data[id];
      if (dat) for (const k in dat) g.setAttribute('data-' + k, dat[k] === null || dat[k] === undefined ? '' : dat[k]);
      const ring = S.ring && S.ring[id];
      g.appendChild(sv('circle', { r: R, style: `fill:${(S.fill && S.fill[id]) || '#fff'};stroke:${ring || (S.stroke && S.stroke[id]) || 'var(--ink)'};stroke-width:${ring ? 3.4 : 1.6}` }));
      const t = sv('text', { y: 4.5, style: `${SERIF};font-size:14px;font-weight:600;text-anchor:middle;fill:var(--ink)` });
      if (S.lab && S.lab[id]) S.lab[id](t); else t.textContent = id;
      g.appendChild(t);
      svg.appendChild(g);
    });
  }
  // vertices on an ellipse: no edge of the drawing passes through a third vertex
  function ellipsePos(V, cx, cy, rx, ry, rot) {
    const pos = {};
    V.forEach((v, i) => {
      const t = rot + 2 * Math.PI * i / V.length;
      pos[v] = [Math.round((cx + rx * Math.cos(t)) * 10) / 10, Math.round((cy + ry * Math.sin(t)) * 10) / 10];
    });
    return pos;
  }

  /* ======================= CLIQUE ≤_P VERTEX-COVER (34.3, 34.5.2) ======================= */
  const P615 = { u: [100, 24], v: [200, 24], z: [32, 82], w: [268, 82], y: [100, 140], x: [200, 140] };
  const V6 = ['u', 'v', 'w', 'x', 'y', 'z'];
  const E615 = ['u-v', 'u-x', 'u-y', 'u-z', 'v-x', 'v-y', 'w-y', 'w-z', 'x-y', 'x-z'];
  const RED_PRESETS = {
    fig: { key: 'fig', V: V6, pos: P615, E: E615, k: 4 },
    no: { key: 'no', V: V6, pos: P615, E: E615.filter((e) => e !== 'u-x'), k: 4 },
  };
  function cliqueInfo(V, Es, k) {
    const has = (a, b) => Es.has(ekey(a, b));
    const miss = (K) => subsets(K, 2).filter(([a, b]) => !has(a, b)).map(([a, b]) => ekey(a, b));
    const ks = subsets(V, k);
    let best = null;
    ks.forEach((K) => { const m = miss(K).length; if (!best || m < best.m) best = { K, m }; });
    let omega = 0, wit = [];
    for (let r = V.length; r >= 1; r--) { const c = subsets(V, r).find((K) => miss(K).length === 0); if (c) { omega = r; wit = c; break; } }
    return { yes: best.m === 0, best: best.K, missing: miss(best.K), nk: ks.length, omega, wit };
  }
  function coverInfo(V, Ebar, s) {
    const unc = (S) => Ebar.filter((e) => { const [a, b] = e.split('-'); return !S.includes(a) && !S.includes(b); });
    const ss = subsets(V, s);
    let best = null;
    ss.forEach((S) => { const m = unc(S).length; if (!best || m < best.m) best = { S, m }; });
    let tau = 0, wit = [];
    for (let r = 0; r <= V.length; r++) { const c = subsets(V, r).find((S) => unc(S).length === 0); if (c) { tau = r; wit = c; break; } }
    return { yes: best.m === 0, best: best.S, uncovered: unc(best.S), ns: ss.length, tau, wit };
  }
  function randomRed() {
    for (let t = 0; t < 400; t++) {
      const n = 5 + rint(2), V = V6.slice(0, n);
      const pairs = subsets(V, 2).map(([a, b]) => ekey(a, b));
      const E = pairs.filter(() => Math.random() < 0.55);
      if (E.length < n || E.length > pairs.length - 3) continue;
      const om = cliqueInfo(V, new Set(E), 2).omega;
      if (om < 2) continue;
      const k = Math.max(3, Math.min(n - 1, om + rint(2)));
      if (om >= k && Math.random() < 0.3) continue;   // keep yes and no roughly balanced
      return { key: 'rand', V, pos: ellipsePos(V, 150, 82, 112, 60, -Math.PI / 2 + (n === 6 ? Math.PI / 6 : 0)), E, k };
    }
  }
  function redFrames(P) {
    const F = [], V = P.V, n = V.length, k = P.k, s = n - k;
    const Es = new Set(P.E), pairs = subsets(V, 2).map(([a, b]) => ekey(a, b));
    const Ebar = pairs.filter((e) => !Es.has(e));
    const CI = cliqueInfo(V, Es, k), VI = coverInfo(V, Ebar, s);
    const fig = P.key === 'fig', no = P.key === 'no';
    const base = { P, V, k, s, E: P.E.slice(), Ebar, cq: CI, vc: VI };
    const snap = (stage, msg, o) => F.push(Object.assign({}, base, { stage, msg, showBar: false, nonG: false, Kset: [], Sset: [], gE: {}, bE: {}, ansVC: null, ansCL: null, sum: false }, o || {}));
    const yes = VI.yes;
    snap(0, `Instance α = ⟨G, k⟩ of CLIQUE${fig ? ' (Figure 34.15(a))' : no ? ' (Figure 34.15(a) without the edge (u, x))' : ''}: does G have a clique of size k = ${k}? ` +
      'We transform CLIQUE instances into VERTEX-COVER instances, so VERTEX-COVER is at least as hard.');
    snap(1, `Reduction F, step 1: go through all C(${n}, 2) = ${pairs.length} pairs u ≠ v. The ${Ebar.length} pairs that are not edges of G (purple, dashed) will be the edges of the complement Ḡ.`, { nonG: true });
    snap(2, `F outputs β = f(α) = ⟨Ḡ, |V| − k⟩ = ⟨Ḡ, ${n} − ${k}⟩ = ⟨Ḡ, ${s}⟩, an instance of VERTEX-COVER${fig ? ' (Figure 34.15(b))' : ''}. Ḡ has ${Ebar.length} edges; F takes O(V²) time, which is polynomial.`, { showBar: true });
    if (yes) {
      const bE = {};
      Ebar.forEach((e) => (bE[e] = 'ok'));
      snap(3, `The decider for VERTEX-COVER (here brute force over all ${VI.ns} sets of ${s} vert${s === 1 ? 'ex' : 'ices'}) answers YES: V − V′ = ${setStr(VI.best)} covers every edge of Ḡ.`, { showBar: true, Sset: VI.best, bE, ansVC: true });
      const K = V.filter((x) => !VI.best.includes(x)), gE = {};
      subsets(K, 2).forEach(([a, b]) => (gE[ekey(a, b)] = 'clq'));
      snap(4, `Copy the answer back: α ∈ CLIQUE, YES. Indeed V′ = V − ${setStr(VI.best)} = ${setStr(K)} is a clique of size |V| − ${s} = ${k} in G: all ${binom(k, 2)} pairs are edges.`, { showBar: true, Sset: VI.best, Kset: K, gE, bE, ansVC: true, ansCL: true });
      Ebar.forEach((e, i) => {
        const [a, b] = e.split('-'), c = VI.best.includes(a) ? a : b;
        const gE2 = Object.assign({}, gE, { [e]: 'hot' }), bE2 = Object.assign({}, bE, { [e]: 'hot' });
        snap(5, `Why (edge ${i + 1} of ${Ebar.length} of Ḡ): (${a}, ${b}) ∈ Ē means (${a}, ${b}) ∉ E, so ${a} and ${b} are not both in the clique V′; hence ${c} ∈ V − V′ covers (${a}, ${b}).`,
          { showBar: true, Sset: VI.best, Kset: K, gE: gE2, bE: bE2, ansVC: true, ansCL: true, hot: e });
      });
    } else {
      const bE = {};
      Ebar.forEach((e) => (bE[e] = VI.uncovered.includes(e) ? 'bad' : 'ok'));
      snap(3, `The decider for VERTEX-COVER answers NO: none of the ${VI.ns} sets of ${s} vert${s === 1 ? 'ex' : 'ices'} covers Ḡ. Best try ${setStr(VI.best)} leaves ${VI.uncovered.map(eStr).join(', ')} uncovered (red).`, { showBar: true, Sset: VI.best, bE, ansVC: false });
      const K = V.filter((x) => !VI.best.includes(x)), gE = {};
      subsets(K, 2).forEach(([a, b]) => { const e = ekey(a, b); gE[e] = Es.has(e) ? 'clq' : 'bad'; });
      snap(4, `Copy the answer back: α ∉ CLIQUE, NO. Check: none of the ${CI.nk} sets of ${k} vertices is a clique; the matching try ${setStr(K)} lacks the edge${VI.uncovered.length > 1 ? 's' : ''} ${VI.uncovered.map(eStr).join(', ')} (red, dashed).`,
        { showBar: true, Sset: VI.best, Kset: K, gE, bE, ansVC: false, ansCL: false });
      snap(5, `The same pair${VI.uncovered.length > 1 ? 's' : ''} on both sides: an edge of Ḡ left uncovered by V − V′ is exactly a missing edge of G inside V′. So a ${s}-cover of Ḡ would give a ${k}-clique of G, and there is none.`,
        { showBar: true, Sset: VI.best, Kset: K, gE, bE, ansVC: false, ansCL: false });
    }
    snap(6, `Brute force agrees: ω(G) = ${CI.omega} and the minimum cover of Ḡ has τ = ${VI.tau} = |V| − ω(G). α ∈ CLIQUE ⇔ f(α) ∈ VERTEX-COVER, so CLIQUE ≤${SUB('P')} VERTEX-COVER: VERTEX-COVER is at least as hard as CLIQUE.`,
      { showBar: true, ansVC: yes, ansCL: CI.yes, sum: true, Kset: CI.wit, Sset: V.filter((x) => !CI.wit.includes(x)),
        gE: Object.fromEntries(subsets(CI.wit, 2).map(([a, b]) => [ekey(a, b), 'clq'])), bE: Object.fromEntries(Ebar.map((e) => [e, 'ok'])) });
    return wrapMsgs(F);
  }

  A.panels['d11-reduction'] = function (root) {
    root.style.minHeight = '462px';
    const box = A.el('div', { class: 'panel', style: 'padding:.4rem .6rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'Figure 34.15 (a yes instance), Figure 34.15 without the edge (u, x) (a no instance), or a random graph' });
    pick.append(A.el('option', { value: 'fig' }, 'Fig. 34.15'), A.el('option', { value: 'no' }, 'no instance'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const info = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, info);
    const pipe = A.el('div', { style: `display:flex;align-items:stretch;gap:.25rem;margin-top:.3rem;${MONO};font-size:.72em` });
    const graphs = A.el('div', { style: 'display:grid;grid-template-columns:1fr 1fr;gap:.6rem;margin-top:.3rem' });
    const cap1 = A.el('div', { class: 'title', style: 'font-weight:700;color:var(--accent2);font-size:.8em;text-align:center' });
    const cap2 = A.el('div', { class: 'title', style: 'font-weight:700;color:var(--accent2);font-size:.8em;text-align:center' });
    const g1 = A.el('div', { class: 'gcanvas', style: 'height:158px;background:#fff' });
    const g2 = A.el('div', { class: 'gcanvas', style: 'height:158px;background:#fff' });
    const c1 = A.el('div'), c2 = A.el('div');
    c1.append(cap1, g1); c2.append(cap2, g2);
    graphs.append(c1, c2);
    const facts = A.el('div', { style: `display:flex;flex-wrap:wrap;gap:.2rem .4rem;align-items:center;margin-top:.3rem;height:1.7em;overflow:hidden;${MONO};font-size:.78em` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[dot(BLUE, BLUE_S), 'V′ (clique) / V − V′ (cover)'], [bar('#8e44ad', true), 'non-edge of G'], [bar(BLUE_S), 'clique edge'],
      [bar('var(--accent3)'), 'covered'], [bar('var(--accent)', true), 'missing / uncovered'], [bar('var(--warn)', true), 'current pair']]);
    box.append(inp, pipe, graphs, facts, keyBox);
    root.appendChild(box);
    const stage = (i, cur, html, st) => `<div data-stage="${i}" style="flex:${st || 1};padding:.2rem .3rem;border-radius:6px;border:1px solid ${cur ? '#d4ac0d' : 'var(--card-border)'};background:${cur ? '#f9e79f' : 'var(--card)'};text-align:center;line-height:1.3">${html}</div>`;
    const arrow = '<div style="align-self:center;color:var(--muted);font-weight:700">→</div>';
    const yn = (b) => (b === null || b === undefined ? '?' : b ? '<b style="color:var(--accent3)">YES</b>' : '<b style="color:var(--accent)">NO</b>');
    const st = new A.Stepper(root, {
      delay: 1300,
      render: (f) => {
        const P = f.P, G = { V: P.V, pos: P.pos, r: 13 };
        const cur = f.stage === 1 ? 1 : f.stage === 2 ? 2 : f.stage === 3 ? 3 : f.stage >= 4 ? 4 : 0;
        pipe.innerHTML = stage(0, cur === 0, `α = ⟨G, ${f.k}⟩<br>CLIQUE instance`) + arrow +
          stage(1, cur === 1, 'F: complement<br>Ḡ, |V| − k') + arrow +
          stage(2, cur === 2, `β = ⟨Ḡ, ${f.s}⟩<br>VERTEX-COVER`) + arrow +
          stage(3, cur === 3, `decider for VC<br>β: ${f.stage >= 3 ? yn(f.ansVC) : '?'}`) + arrow +
          stage(4, cur === 4, `copied back<br>α: ${f.stage >= 4 ? yn(f.ansCL) : '?'}`);
        info.innerHTML = `|V| = <b>${f.V.length}</b>, |E| = <b>${f.E.length}</b>, |Ē| = <b>${f.showBar || f.nonG ? f.Ebar.length : '?'}</b>`;
        cap1.innerHTML = `G = (V, E): CLIQUE, k = ${f.k}`;
        cap2.innerHTML = `Ḡ = (V, Ē): VERTEX-COVER, |V| − k = ${f.s}`;
        // G
        const S1 = { E: [], fill: {}, stroke: {}, data: {} };
        f.E.forEach((e) => { const [a, b] = e.split('-'); S1.E.push([a, b, f.gE[e] || 'base']); });
        if (f.nonG) f.Ebar.forEach((e) => { const [a, b] = e.split('-'); S1.E.push([a, b, 'non']); });
        Object.keys(f.gE).forEach((e) => { if (!f.E.includes(e)) { const [a, b] = e.split('-'); S1.E.push([a, b, f.gE[e]]); } });
        P.V.forEach((x) => { const on = f.Kset.includes(x); S1.fill[x] = on ? BLUE : TAN; S1.stroke[x] = on ? BLUE_S : TAN_S; S1.data[x] = { ink: on ? 1 : 0 }; });
        const svg1 = sv('svg', { viewBox: '0 0 300 164', preserveAspectRatio: 'xMidYMid meet' });
        drawUG(svg1, G, S1);
        g1.replaceChildren(svg1);
        // Ḡ
        if (f.showBar) {
          const S2 = { E: [], fill: {}, stroke: {}, data: {} };
          f.Ebar.forEach((e) => { const [a, b] = e.split('-'); S2.E.push([a, b, f.bE[e] || 'base']); });
          P.V.forEach((x) => { const on = f.Sset.includes(x); S2.fill[x] = on ? BLUE : TAN; S2.stroke[x] = on ? BLUE_S : TAN_S; S2.data[x] = { ins: on ? 1 : 0 }; });
          const svg2 = sv('svg', { viewBox: '0 0 300 164', preserveAspectRatio: 'xMidYMid meet' });
          drawUG(svg2, G, S2);
          g2.replaceChildren(svg2);
        } else g2.innerHTML = `<div class="counter" style="display:flex;height:100%;align-items:center;justify-content:center;margin:0">Ḡ is built by F (${f.stage === 0 ? 'next steps' : 'next step'})</div>`;
        const known = f.stage >= 3;
        facts.dataset.clique = f.cq.yes ? 1 : 0; facts.dataset.cover = f.vc.yes ? 1 : 0;
        facts.dataset.omega = f.cq.omega; facts.dataset.tau = f.vc.tau;
        facts.innerHTML = '<b style="color:var(--accent2)">brute force</b>' +
          pill(`⟨Ḡ, ${f.s}⟩ ∈ VC: ${known ? yn(f.vc.yes) : '?'}`, '', 'margin:0') +
          pill(`⟨G, ${f.k}⟩ ∈ CLIQUE: ${f.stage >= 4 ? yn(f.cq.yes) : '?'}`, '', 'margin:0') +
          (f.sum ? pill(`ω(G) = ${f.cq.omega}, τ(Ḡ) = ${f.vc.tau} = ${f.V.length} − ${f.cq.omega}`, 'ok', 'margin:0') : '');
      },
    });
    const run = (P) => st.load(redFrames(P));
    pick.onchange = () => run(pick.value === 'rand' ? randomRed() : RED_PRESETS[pick.value]);
    rnd.onclick = () => { pick.value = 'rand'; run(randomRed()); };
    st.status.style.minHeight = '5.6em';
    root._st = st;
    run(RED_PRESETS.fig);
  };

  /* ======================= 3-CNF-SAT ≤_P CLIQUE (Theorem 34.11) ======================= */
  // a literal is ±i for x_i / ¬x_i; a clause is an array of three literals
  const PHI_FIG = [[1, -2, -3], [-1, 2, 3], [1, 2, 3]];
  const PHI_2 = [[-1, 2, 3], [1, -2, 3], [1, 2, -3]];
  const litHtml = (l) => `${l < 0 ? '¬' : ''}x${SUB(Math.abs(l))}`;
  const clauseHtml = (c) => '(' + c.map(litHtml).join(' ∨ ') + ')';
  const litTxt = (l) => (l < 0 ? '¬' : '') + 'x' + Math.abs(l);
  function litLabel(l) {
    return (t) => {
      t.setAttribute('style', `${SERIF};font-size:13px;font-weight:600;text-anchor:middle;fill:var(--ink)`);
      t.appendChild(document.createTextNode((l < 0 ? '¬' : '') + 'x'));
      t.appendChild(sv('tspan', { dy: 3, style: 'font-size:9.5px;font-style:normal' }, String(Math.abs(l))));
    };
  }
  // layout of Figure 34.14: C1 on top, C2 the left column, C3 the right column
  const PCL = { '11': [118, 34], '12': [180, 34], '13': [242, 34], '21': [52, 98], '22': [52, 148], '23': [52, 198],
    '31': [308, 98], '32': [308, 148], '33': [308, 198] };
  const valOf = (l, asg) => (l > 0 ? asg[l - 1] : 1 - asg[-l - 1]);
  function randomPhi() {
    for (;;) {
      const phi = [0, 1, 2].map(() => [1, 2, 3].map((i) => (Math.random() < 0.5 ? i : -i)));
      const keys = phi.map((c) => c.join(','));
      if (new Set(keys).size === 3) return phi;
    }
  }
  function clqFrames(phi, mode, key) {
    const F = [], kk = phi.length, V = [], lit = {};
    phi.forEach((c, r) => c.forEach((l, i) => { const id = `${r + 1}${i + 1}`; V.push(id); lit[id] = l; }));
    const cons = (a, b) => a[0] !== b[0] && lit[a] !== -lit[b];
    const allE = subsets(V, 2).filter(([a, b]) => cons(a, b)).map(([a, b]) => ekey(a, b));
    const cross = subsets(V, 2).filter(([a, b]) => a[0] !== b[0]).length;
    // brute force: truth table and the 3-cliques (= consistent one-per-triple picks)
    const rows = [];
    for (let m = 0; m < 8; m++) {
      const asg = [(m >> 2) & 1, (m >> 1) & 1, m & 1];
      const cl = phi.map((c) => (c.some((l) => valOf(l, asg)) ? 1 : 0));
      rows.push({ asg, cl, sat: cl.every((x) => x) ? 1 : 0 });
    }
    const Es = new Set(allE);
    const cliques = subsets(V, kk).filter((K) => subsets(K, 2).every(([a, b]) => Es.has(ekey(a, b))));
    const nsat = rows.filter((r) => r.sat).length;
    const fig = key === 'fig';
    const base = { phi, V, lit, allE, rows, cliques, nsat, key, mode };
    let shown = [], E = [];
    const snap = (msg, o) => F.push(Object.assign({}, base, { msg, shown: shown.slice(), E: E.slice(), Kset: [], tmp: null, hiRows: [], trueLit: [], line: '', done: false }, o || {}));
    snap(`Reduce the 3-CNF formula φ${fig ? ' of Figure 34.14' : ''} (k = ${kk} clauses) to a CLIQUE instance ⟨G, ${kk}⟩: G will have a clique of size ${kk} if and only if φ is satisfiable.`);
    phi.forEach((c, r) => {
      c.forEach((l, i) => shown.push(`${r + 1}${i + 1}`));
      snap(`Clause C${SUB(r + 1)} = ${clauseHtml(c)}: place a triple of vertices v${SUB(1)}${'<sup style="font-size:.75em;line-height:0">' + (r + 1) + '</sup>'}, v${SUB(2)}<sup style="font-size:.75em;line-height:0">${r + 1}</sup>, v${SUB(3)}<sup style="font-size:.75em;line-height:0">${r + 1}</sup>, one per literal.`, { line: `C${r + 1}` });
    });
    snap('Edge rule: add (v<sub style="font-size:.75em;line-height:0">i</sub><sup style="font-size:.75em;line-height:0">r</sup>, v<sub style="font-size:.75em;line-height:0">j</sub><sup style="font-size:.75em;line-height:0">s</sup>) when r ≠ s (different triples) and the literals are consistent (neither is the negation of the other). No edges inside a triple.');
    const first = '11';
    V.filter((v) => v[0] !== '1').forEach((v) => {
      const ok = cons(first, v), r = v[0];
      if (ok) { E.push(ekey(first, v)); snap(`From ${litHtml(lit[first])} in C${SUB(1)} to ${litHtml(lit[v])} in C${SUB(r)}: different triples, consistent literals, so the edge is added.`, { tmp: [first, v, 'add'] }); }
      else snap(`From ${litHtml(lit[first])} in C${SUB(1)} to ${litHtml(lit[v])} in C${SUB(r)}: ${litHtml(lit[first])} and ${litHtml(lit[v])} are complements (inconsistent), so there is no edge.`, { tmp: [first, v, 'bad'] });
    });
    E = allE.slice();
    snap(`All other pairs by the same rule: of the ${cross} pairs in different triples, ${cross - allE.length} are complementary, so G has |V| = ${V.length} vertices and |E| = ${allE.length} edges. Built in polynomial time.`);
    const demo = {};
    if (mode === 'asg') {
      const sat = rows.filter((r) => r.sat);
      let asgs, pickK;
      if (fig) asgs = [[0, 0, 1], [1, 0, 1]];
      else asgs = [sat[rint(sat.length)].asg];
      const a0 = asgs[0];
      if (fig) pickK = ['12', '23', '33'];
      else pickK = phi.map((c, r) => `${r + 1}${c.findIndex((l) => valOf(l, a0)) + 1}`);
      const trueLit = V.filter((v) => valOf(lit[v], a0) && (!fig || Math.abs(lit[v]) !== 1));
      const hi = rows.map((r, i) => (asgs.some((a) => a.join() === r.asg.join()) ? i : -1)).filter((i) => i >= 0);
      const aTxt = fig ? 'x<sub style="font-size:.75em;line-height:0">2</sub> = 0, x<sub style="font-size:.75em;line-height:0">3</sub> = 1 (x<sub style="font-size:.75em;line-height:0">1</sub> either)' : a0.map((b, i) => `x${SUB(i + 1)} = ${b}`).join(', ');
      snap(`A satisfying assignment: ${aTxt}. Ringed: literals that it makes 1 (true); every clause has at least one.`, { trueLit, hiRows: hi });
      const K = pickK, KE = subsets(K, 2).map(([a, b]) => ekey(a, b));
      demo.K = K; demo.hi = hi;
      snap(`Pick one true literal per clause: ${K.map((v) => `${litHtml(lit[v])} from C${SUB(v[0])}`).join(', ')}. Any two are both true, hence consistent, hence joined: V′ is a clique of size ${kk}.`, { trueLit, hiRows: hi, Kset: K, KE });
    } else {
      const K = cliques[0], KE = subsets(K, 2).map(([a, b]) => ekey(a, b));
      const asg = [null, null, null];
      K.forEach((v) => { const l = lit[v]; asg[Math.abs(l) - 1] = l > 0 ? 1 : 0; });
      const hi = rows.map((r, i) => (r.asg.every((b, j) => asg[j] === null || asg[j] === b) ? i : -1)).filter((i) => i >= 0);
      demo.K = K; demo.hi = hi;
      snap(`Conversely, suppose G has a clique V′ of size ${kk} (brute force finds ${setStr(K.map((v) => litHtml(lit[v])))}). There are no edges inside a triple, so V′ has exactly one vertex per triple.`, { Kset: K, KE });
      snap(`Assign 1 to each literal of V′: ${asg.map((b, i) => `x${SUB(i + 1)} = ${b === null ? 'any' : b}`).join(', ')}. No edge joins x${SUB('i')} and ¬x${SUB('i')}, so this is consistent, and it satisfies every clause.`, { Kset: K, KE, hiRows: hi, trueLit: K });
    }
    // an inconsistent pick: one vertex per triple but not a clique
    const bad = (() => {
      for (const K of subsets(V, kk)) {
        if (new Set(K.map((v) => v[0])).size !== kk) continue;
        const m = subsets(K, 2).filter(([a, b]) => !Es.has(ekey(a, b)));
        if (m.length === 1) return { K, m: ekey(m[0][0], m[0][1]) };
      }
      return null;
    })();
    if (bad) {
      const [a, b] = bad.m.split('-');
      snap(`One vertex per triple is not enough: ${bad.K.map((v) => litHtml(lit[v])).join(', ')} contains ${litHtml(lit[a])} and ${litHtml(lit[b])}, which have no edge (red), so it is not a clique and gives no consistent assignment.`,
        { Kset: bad.K, KE: subsets(bad.K, 2).map(([p, q]) => ekey(p, q)).filter((e) => e !== bad.m), tmp: [a, b, 'bad'], badPick: bad.K });
    }
    snap(`Brute force agrees: φ has ${nsat} satisfying assignments of 8 and G has ${cliques.length} cliques of size ${kk}. φ satisfiable ⇔ G has a ${kk}-clique, so 3-CNF-SAT ≤${SUB('P')} CLIQUE.`, { done: true,
      Kset: demo.K, KE: subsets(demo.K, 2).map(([a, b]) => ekey(a, b)), hiRows: demo.hi });
    return wrapMsgs(F);
  }

  A.panels['d11-clique'] = function (root) {
    root.style.minHeight = '452px';
    const lay = A.el('div', { class: 'layout', style: 'grid-template-columns:minmax(0,1fr) 262px;gap:.7rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'the formula of Figure 34.14 (assignment → clique), a second formula (clique → assignment), or a random 3-CNF formula' });
    pick.append(A.el('option', { value: 'fig' }, 'Fig. 34.14'), A.el('option', { value: 'phi2' }, 'clique → φ'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const cnt = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, cnt);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.2rem;height:236px;background:#fff' });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.2rem;gap:.45rem' });
    keyBox.innerHTML = legendHtml([[dot(BLUE, BLUE_S), 'V′'], [dot('#fff', OKC), 'true literal'], [bar(BLUE_S), 'edge in V′'], [bar(ORANGE), 'edge added'], [bar('var(--accent)', true), 'no edge']]);
    left.append(inp, gbox, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.4rem' });
    const fbox = A.el('div', { class: 'card', style: 'padding:.35rem .5rem' });
    const tbox = A.el('div', { class: 'card', style: 'padding:.25rem .3rem;font-size:.8em' });
    side.append(fbox, tbox);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1100,
      render: (f) => {
        const G = { V: f.V, pos: PCL, r: 17 };
        const S = { E: [], fill: {}, stroke: {}, ring: {}, lab: {}, data: {}, tag: [] };
        const KE = new Set(f.KE || []);
        f.E.forEach((e) => {
          const [a, b] = e.split('-');
          if (f.tmp && ekey(f.tmp[0], f.tmp[1]) === e) return;
          S.E.push([a, b, KE.has(e) ? 'clq' : f.done || f.Kset.length ? 'faint' : 'base']);
        });
        if (f.tmp) S.E.push([f.tmp[0], f.tmp[1], f.tmp[2]]);
        const show = new Set(f.shown);
        const Gs = { V: f.V.filter((v) => show.has(v)), pos: PCL, r: 17 };
        Gs.V.forEach((v) => {
          const on = f.Kset.includes(v);
          S.fill[v] = on ? BLUE : TAN; S.stroke[v] = on ? BLUE_S : TAN_S;
          if (f.trueLit.includes(v)) S.ring[v] = OKC;
          S.lab[v] = litLabel(f.lit[v]);
          S.data[v] = { lit: litTxt(f.lit[v]), ink: on ? 1 : 0 };
        });
        [['1', [92, 38, 'C1', 'end']], ['2', [52, 70, 'C2']], ['3', [308, 70, 'C3']]].forEach(([r, t]) => { if (show.has(r + '1')) S.tag.push(t); });
        const svg = sv('svg', { viewBox: '0 0 360 224', preserveAspectRatio: 'xMidYMid meet' });
        drawUG(svg, Gs, S);
        gbox.replaceChildren(svg);
        cnt.innerHTML = `|V| = <b>${f.shown.length}</b>, |E| = <b>${f.E.length}</b>, k = <b>${f.phi.length}</b>`;
        fbox.innerHTML = `<div class="title">φ = C${SUB(1)} ∧ C${SUB(2)} ∧ C${SUB(3)}</div>` + f.phi.map((c, r) =>
          `<div data-clause="${c.map(litTxt).join(' ')}" style="${MONO};font-size:.95em;${f.line === 'C' + (r + 1) ? 'background:#f9e79f;border-radius:3px;' : ''}">C${SUB(r + 1)} = ${clauseHtml(c)}</div>`).join('');
        const cls = {};
        f.hiRows.forEach((i) => { for (let j = 0; j < 7; j++) cls[i + ',' + j] = 'path'; });
        tbox.dataset.nsat = f.nsat; tbox.dataset.ncliques = f.cliques.length;
        A.tableView(tbox, { corner: '', cols: ['x₁', 'x₂', 'x₃', 'C₁', 'C₂', 'C₃', 'φ'], cls,
          rows: f.rows.map((r, i) => ({ head: String(i), cells: r.asg.concat(r.cl, [r.sat]) })) });
        tbox.querySelector('table').style.margin = '0 auto';
        tbox.querySelectorAll('th,td').forEach((c) => (c.style.padding = '.06rem .36rem'));
      },
    });
    const run = (k) => st.load(k === 'fig' ? clqFrames(PHI_FIG, 'asg', 'fig') : k === 'phi2' ? clqFrames(PHI_2, 'clq', 'phi2') : clqFrames(randomPhi(), 'asg', 'rand'));
    pick.onchange = () => run(pick.value);
    rnd.onclick = () => { pick.value = 'rand'; run('rand'); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run('fig');
  };

  /* ======================= APPROX-VERTEX-COVER (CLRS 35.1) ======================= */
  // verbatim CLRS 4e p. 1107
  const AVC_CODE = [
    'APPROX-VERTEX-COVER(G)',
    '  C = ∅',
    '  E′ = G.E',
    '  while E′ ≠ ∅',
    '      let (u, v) be an arbitrary edge of E′',
    '      C = C ∪ {u, v}',
    '      remove from E′ edge (u, v) and every edge incident on either u or v',
    '  return C',
  ];
  // Figure 35.1; E′ is scanned in this order, so line 4 makes the figure's choices (b, c), (e, f), (d, g)
  const FIG351 = {
    key: 'fig351', V: ['a', 'b', 'c', 'd', 'e', 'f', 'g'],
    pos: { b: [30, 24], c: [110, 24], d: [190, 24], a: [30, 106], e: [110, 106], f: [190, 106], g: [270, 106] },
    E: ['b-c', 'e-f', 'd-g', 'a-b', 'c-d', 'c-e', 'd-e', 'd-f'],
  };
  function randomAVC() {
    for (let t = 0; t < 500; t++) {
      const n = 6 + rint(2), V = 'abcdefg'.slice(0, n).split('');
      const pairs = subsets(V, 2).map(([a, b]) => ekey(a, b));
      const E = shuffle(pairs.slice()).slice(0, 7 + rint(4));
      if (V.some((v) => !E.some((e) => e.split('-').includes(v)))) continue;
      return { key: 'rand', V, pos: ellipsePos(V, 150, 65, 122, 49, -Math.PI / 2), E };
    }
  }
  function minCover(V, E) {
    for (let r = 0; r <= V.length; r++) {
      const c = subsets(V, r).find((S) => E.every((e) => { const [a, b] = e.split('-'); return S.includes(a) || S.includes(b); }));
      if (c) return c;
    }
  }
  function avcFrames(G) {
    const F = [], fig = G.key === 'fig351', V = G.V;
    let C = [], Ep = null, Aset = [], gone = [], pick = null, just = [], phase = 'run', opt = null;
    const snap = (line, msg, o) => F.push(Object.assign({ G, line, msg, C: C.slice(), Ep: Ep && Ep.slice(), A: Aset.slice(), gone: gone.slice(), pick, just: just.slice(), phase, opt }, o || {}));
    snap(0, fig ? 'APPROX-VERTEX-COVER(G) on Figure 35.1(a): 7 vertices, 8 edges. Line 4 may take any edge of E′; we make the choices of Figure 35.1.'
      : `APPROX-VERTEX-COVER on a random graph (${V.length} vertices, ${G.E.length} edges). Line 4 takes the first edge of E′ in a random order (shown in the list).`);
    snap(1, 'Line 1: C = ∅. C will hold the vertex cover under construction.');
    Ep = G.E.slice();
    snap(2, `Line 2: E′ = G.E, a copy of all ${Ep.length} edges. E′ holds the edges not yet covered by C.`);
    let it = 0;
    while (Ep.length) {
      pick = Ep[0]; just = [];
      const [u, v] = pick.split('-');
      snap([3, 4], `E′ ≠ ∅ (|E′| = ${Ep.length}). Line 4: let (u, v) be an arbitrary edge of E′: ${fig ? `Figure 35.1(${'bcd'[it]}) takes` : 'take'} (${u}, ${v}). Neither ${u} nor ${v} is in C yet.`);
      C.push(u, v);
      snap(5, `Line 5: C = C ∪ {${u}, ${v}} = ${setStr(C)}.`);
      just = Ep.filter((e) => e !== pick && e.split('-').some((x) => x === u || x === v));
      Ep = Ep.filter((e) => e !== pick && !just.includes(e));
      Aset.push(pick);
      pick = null;
      snap(6, `Line 6: remove (${u}, ${v}) and every edge incident on ${u} or ${v}${just.length ? ': ' + just.map(eStr).join(', ') + ' (dashed, now covered)' : ' (no other edge touches them)'}. |E′| = ${Ep.length}.`);
      gone = gone.concat(just); just = [];
      it++;
    }
    snap(3, 'Line 3: E′ = ∅, so every edge of G.E is covered and the while loop ends.');
    phase = 'ret';
    snap(7, `Line 7: return C = ${setStr(C.slice().sort())}, |C| = ${C.length}${fig ? ' (Figure 35.1(e))' : ''}. The picked edges A = ${setStr(Aset.map(eStr))} share no endpoint: A is a matching.`);
    opt = minCover(V, G.E);
    phase = 'opt';
    snap(7, `Brute force over all vertex subsets: an optimal cover is C* = ${setStr(opt)}, |C*| = ${opt.length}${fig ? ' (Figure 35.1(f))' : ''}. The algorithm never computes C*; we only compare.`);
    phase = 'bound';
    const own = Aset.map((e) => e.split('-').find((x) => opt.includes(x)));
    snap(7, `Theorem 35.1: C* must cover every edge of A, and no vertex covers two of them, so |C*| ≥ |A| = ${Aset.length}. Hence |C| = 2|A| = ${C.length} ≤ 2|C*| = ${2 * opt.length}; ratio ${C.length}/${opt.length} = ${(C.length / opt.length).toFixed(2).replace(/\.?0+$/, '')}.`, { own });
    return wrapMsgs(F);
  }

  A.panels['d11-vertex-cover'] = function (root) {
    root.style.minHeight = '461px';
    const lay = A.el('div', { class: 'layout wide-code', style: 'grid-template-columns:minmax(0,1fr) 300px;gap:.75rem' });
    const left = A.el('div', { class: 'panel', style: 'padding:.4rem .55rem' });
    const inp = A.el('div', { class: 'controls', style: 'margin-top:0' });
    const pick = A.el('select', { 'aria-label': 'preset', title: 'CLRS Figure 35.1, or a random graph with a random edge order' });
    pick.append(A.el('option', { value: 'fig351' }, 'Fig. 35.1'), A.el('option', { value: 'rand' }, 'random'));
    const rnd = A.el('button', { class: 'btn reset', type: 'button' }, 'Random');
    const cBox = A.el('span', { class: 'counter', style: `margin-left:auto;${MONO};font-size:.8em;color:var(--ink);white-space:nowrap` });
    inp.append(pick, rnd, cBox);
    const gbox = A.el('div', { class: 'gcanvas', style: 'margin-top:.15rem;height:176px;background:#fff' });
    const elist = A.el('div', { style: `height:3.6em;display:flex;flex-wrap:wrap;align-content:flex-start;gap:2px 3px;overflow:hidden;${MONO};font-size:.8em;margin-top:.25rem` });
    const keyBox = A.el('div', { class: 'legend', style: 'margin-top:.15rem;gap:.45rem' });
    left.append(inp, gbox, elist, keyBox);
    const side = A.el('div', { class: 'side', style: 'gap:.4rem' });
    const codeBox = A.el('div'), card = A.el('div', { class: 'card', style: `height:9.6em;overflow:hidden;${MONO};font-size:.78em;line-height:1.5` });
    side.append(codeBox, card);
    lay.append(left, side);
    root.appendChild(lay);
    const st = new A.Stepper(root, {
      delay: 1000,
      render: (f) => {
        const G = f.G, S = { E: [], fill: {}, stroke: {}, ring: {}, data: {} };
        const optMode = f.phase === 'opt' || f.phase === 'bound';
        G.E.forEach((e) => {
          const [a, b] = e.split('-');
          let kind = 'base';
          if (f.A.includes(e)) kind = 'A';
          else if (f.pick === e) kind = 'pick';
          else if (f.just.includes(e)) kind = 'cut';
          else if (f.gone.includes(e)) kind = optMode || f.phase === 'ret' ? 'base' : 'gone';
          if (f.pick === e) kind = 'pick';
          S.E.push([a, b, kind]);
        });
        const inSet = optMode ? f.opt : f.C;
        G.V.forEach((v) => {
          const on = inSet.includes(v);
          S.fill[v] = on ? BLUE : TAN; S.stroke[v] = on ? BLUE_S : TAN_S;
          S.data[v] = { inc: f.C.includes(v) ? 1 : 0, inopt: f.opt && f.opt.includes(v) ? 1 : 0 };
        });
        if (f.pick) f.pick.split('-').forEach((v) => (S.ring[v] = ORANGE));
        if (f.own) f.own.forEach((v) => (S.ring[v] = 'var(--accent)'));
        const svg = sv('svg', { viewBox: '0 0 300 130', preserveAspectRatio: 'xMidYMid meet' });
        drawUG(svg, { V: G.V, pos: G.pos, r: 13 }, S);
        gbox.replaceChildren(svg);
        A.codeView(codeBox, AVC_CODE, f.line);
        cBox.innerHTML = optMode ? `|C*| = <b>${f.opt.length}</b>, |C| = <b>${f.C.length}</b>` : `|C| = <b>${f.C.length}</b>, |E′| = <b>${f.Ep ? f.Ep.length : '–'}</b>`;
        keyBox.innerHTML = legendHtml(optMode ? [[dot(BLUE, BLUE_S), 'optimal cover C*'], [bar(BLUE_S), 'A (picked edges)'], [dot('#fff', 'var(--accent)'), 'endpoint of A in C*']]
          : [[dot(BLUE, BLUE_S), 'in C'], [bar(ORANGE), '(u, v), line 4'], [bar(BLUE_S), 'set A'], [bar('var(--accent)', true), 'removed now'], [bar('#c8ccce', true), 'removed']]);
        elist.dataset.ep = f.Ep ? f.Ep.join(' ') : '';
        elist.innerHTML = `<b style="color:var(--accent2);margin-right:.15rem;align-self:center">E′</b>` + (f.Ep === null
          ? '<span class="counter" style="align-self:center">copied from G.E in line 2</span>'
          : G.E.map((e) => {
            const inE = f.Ep.includes(e) || f.pick === e || f.just.includes(e);
            const stl = f.pick === e ? '' : f.A.includes(e) ? 'background:#d6eaf8;border-color:#2e86c1;text-decoration:line-through' : !inE ? 'opacity:.45;text-decoration:line-through' : f.just.includes(e) ? 'background:#f5b7b1;border-color:var(--accent)' : '';
            return pill(eStr(e), f.pick === e ? 'on' : '', `margin:0;padding:.02rem .3rem;font-size:.82em;${stl}`, ` data-k="${e}"`);
          }).join(''));
        const ratio = f.opt ? (f.C.length / f.opt.length).toFixed(2).replace(/\.?0+$/, '') : '';
        card.dataset.a = f.A.join(' '); card.dataset.c = f.C.slice().sort().join(' '); card.dataset.opt = f.opt ? f.opt.join(' ') : '';
        card.innerHTML = `<div class="title" style="font-family:system-ui,sans-serif">Theorem 35.1 (bound)</div>` +
          `<div>A = ${f.A.length ? setStr(f.A.map(eStr)) : '∅'}</div>` +
          `<div>|C| = 2|A| = ${2 * f.A.length}</div>` +
          `<div>|C*| = ${f.opt ? `${f.opt.length}, C* = ${setStr(f.opt)}` : '? (brute force at the end)'}</div>` +
          `<div>${f.phase === 'bound' ? `<b>|A| ≤ |C*|</b>: ${f.C.length} ≤ 2·${f.opt.length}, ratio ${ratio}` : f.opt ? `ratio |C|/|C*| = ${ratio}` : ''}</div>`;
      },
    });
    const run = (G) => st.load(avcFrames(G));
    pick.onchange = () => run(pick.value === 'fig351' ? FIG351 : randomAVC());
    rnd.onclick = () => { pick.value = 'rand'; run(randomAVC()); };
    st.status.style.minHeight = '4.2em';
    root._st = st;
    run(FIG351);
  };
})();
