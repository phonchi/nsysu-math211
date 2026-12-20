/* MATH211 shared animation core.
   A panel precomputes a list of frames (plain state snapshots); the Stepper
   gives play / step back / step forward / reset / speed controls over them,
   so students can step backwards as well as forwards.
   Views render one frame into a container: array bars, pseudocode with the
   active line, tables (DP / distance tables) and small SVG graphs.
   Each panel file calls A211.mount(rootId, buildFn) after this script. */
(function () {
  'use strict';
  const A211 = (window.A211 = window.A211 || {});

  function el(tag, attrs, html) {
    const e = document.createElement(tag);
    if (attrs) for (const k in attrs) {
      if (k === 'class') e.className = attrs[k];
      else if (k === 'style') e.style.cssText = attrs[k];
      else e.setAttribute(k, attrs[k]);
    }
    if (html !== undefined) e.innerHTML = html;
    return e;
  }
  A211.el = el;
  A211.esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));

  /* ---------- Stepper ---------- */
  class Stepper {
    constructor(root, opts) {
      this.root = root;
      this.render = opts.render;
      this.frames = [];
      this.i = 0;
      this.timer = null;
      this.delay = opts.delay || 900;
      const bar = el('div', { class: 'controls' });
      this.bPlay = el('button', { class: 'btn play', type: 'button' }, '▶ Play');
      this.bBack = el('button', { class: 'btn', type: 'button' }, '◀ Back');
      this.bNext = el('button', { class: 'btn', type: 'button' }, 'Step ▶');
      this.bReset = el('button', { class: 'btn reset', type: 'button' }, '↺ Reset');
      this.speed = el('input', { type: 'range', min: '150', max: '2000', step: '50', value: String(2150 - this.delay), title: 'speed' });
      this.counter = el('span', { class: 'counter' });
      bar.append(this.bPlay, this.bBack, this.bNext, this.bReset, el('span', { class: 'counter' }, 'speed'), this.speed, this.counter);
      (opts.controlsHost || root).appendChild(bar);
      this.status = el('div', { class: 'status' });
      (opts.statusHost || root).appendChild(this.status);
      this.bPlay.onclick = () => (this.timer ? this.pause() : this.play());
      this.bNext.onclick = () => { this.pause(); this.go(this.i + 1); };
      this.bBack.onclick = () => { this.pause(); this.go(this.i - 1); };
      this.bReset.onclick = () => { this.pause(); this.go(0); };
      this.speed.oninput = () => { this.delay = 2150 - Number(this.speed.value); if (this.timer) { this.pause(); this.play(); } };
    }
    load(frames) { this.pause(); this.frames = frames; this.go(0); }
    go(k) {
      if (!this.frames.length) return;
      this.i = Math.max(0, Math.min(this.frames.length - 1, k));
      const f = this.frames[this.i];
      this.render(f, this.i);
      this.status.innerHTML = f.msg || '';
      this.counter.textContent = `${this.i + 1} / ${this.frames.length}`;
      this.bBack.disabled = this.i === 0;
      this.bNext.disabled = this.i === this.frames.length - 1;
      if (this.i === this.frames.length - 1) this.pause();
    }
    play() {
      if (this.i >= this.frames.length - 1) this.go(0);
      this.bPlay.textContent = '❚❚ Pause';
      this.bPlay.classList.add('on');
      this.timer = setInterval(() => this.go(this.i + 1), this.delay);
    }
    pause() {
      if (this.timer) clearInterval(this.timer);
      this.timer = null;
      this.bPlay.textContent = '▶ Play';
      this.bPlay.classList.remove('on');
    }
  }
  A211.Stepper = Stepper;

  /* ---------- Array view ----------
     frame: {a:[...], cls:{i:'key'|'cmp'|...}, tags:{i:'j'}, dim:[i...], base:0|1} */
  A211.arrayView = function (host, f, opt) {
    opt = opt || {};
    const a = f.a, max = Math.max(1, ...a.filter((x) => typeof x === 'number').map(Math.abs));
    const H = opt.height || 120, base = f.base === undefined ? (opt.base || 0) : f.base;
    const wrap = el('div', { class: 'arr' });
    a.forEach((v, i) => {
      const c = el('div', { class: 'cell' });
      c.appendChild(el('div', { class: 'tag' }, (f.tags && f.tags[i]) || ''));
      const cls = ['bar'];
      if (f.cls && f.cls[i]) cls.push(...String(f.cls[i]).split(' '));
      if (f.dim && f.dim.includes(i)) cls.push('dim');
      const h = v === null || v === undefined ? 28 : 22 + Math.round((H - 22) * Math.abs(v) / max);
      c.appendChild(el('div', { class: cls.join(' '), style: `height:${h}px` }, v === null || v === undefined ? '' : A211.esc(v)));
      c.appendChild(el('div', { class: 'idx' }, String(i + base)));
      wrap.appendChild(c);
    });
    host.replaceChildren(wrap);
  };

  /* ---------- Pseudocode view ----------
     lines: array of strings (leading spaces kept); active: 1-based line number(s) */
  A211.codeView = function (host, lines, active) {
    // lines[0] is the procedure header (unnumbered, as in CLRS); body lines are
    // numbered 1..n. active: body line number(s); 0 highlights the header.
    const on = new Set([].concat(active === undefined ? [] : active));
    const box = el('div', { class: 'code' });
    lines.forEach((t, k) => {
      // a wrapped line continues under its own indentation, 2 columns further in
      const ind = (t.match(/^ */)[0].length + 2) + 'ch';
      const ln = el('span', { class: 'ln' + (on.has(k) ? ' on' : ''),
        style: `padding-left:calc(.5rem + 2.2em + ${ind});text-indent:calc(-2.2em - ${ind})` });
      ln.innerHTML = `<span class="no">${k === 0 ? '' : k}</span>${A211.esc(t)}`;
      box.appendChild(ln);
    });
    host.replaceChildren(box);
  };

  /* ---------- Table view ----------
     t: {cols:[...], rows:[{head, cells:[...]}], cls:{'r,c':'cur'|'dep'|'path'}} */
  A211.tableView = function (host, t) {
    const tb = el('table', { class: 'tbl' });
    if (t.cols) {
      const tr = el('tr');
      tr.appendChild(el('th', null, A211.esc(t.corner || '')));
      t.cols.forEach((c) => tr.appendChild(el('th', null, A211.esc(c))));
      tb.appendChild(tr);
    }
    t.rows.forEach((r, i) => {
      const tr = el('tr');
      if (r.head !== undefined) tr.appendChild(el('th', null, A211.esc(r.head)));
      r.cells.forEach((v, j) => {
        let c = (t.cls && t.cls[i + ',' + j]) || '';
        if (v === null || v === undefined || v === '') c += ' empty';
        tr.appendChild(el('td', { class: c.trim() }, v === null || v === undefined ? '·' : A211.esc(v)));
      });
      tb.appendChild(tr);
    });
    host.replaceChildren(tb);
  };

  /* ---------- Graph view ----------
     g: {nodes:{id:{x,y,label?}}, edges:[{u,v,w?,dir?}], w:600, h:300}
     f: {node:{id:'gray'|'black'|'cur'|...}, meta:{id:'text'}, edge:{'u-v':'tree'|...}} */
  const SVGNS = 'http://www.w3.org/2000/svg';
  function sv(tag, attrs, text) {
    const e = document.createElementNS(SVGNS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    if (text !== undefined) e.textContent = text;
    return e;
  }
  A211.graphView = function (host, g, f) {
    f = f || {};
    const W = g.w || 600, H = g.h || 300, R = g.r || 17;
    const svg = sv('svg', { viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'xMidYMid meet' });
    const defs = sv('defs', {});
    ['default', 'hot'].forEach((n) => {
      const m = sv('marker', { id: 'a211arr-' + n, viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '7', markerHeight: '7', orient: 'auto-start-reverse' });
      m.appendChild(sv('path', { d: 'M0,0 L10,5 L0,10 z', fill: n === 'hot' ? '#c0392b' : '#7f8c8d' }));
      defs.appendChild(m);
    });
    svg.appendChild(defs);
    const key = (e) => e.u + '-' + e.v;
    g.edges.forEach((e) => {
      const a = g.nodes[e.u], b = g.nodes[e.v];
      const dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy) || 1;
      const off = e.bend || 0, nx = -dy / L, ny = dx / L;
      const x1 = a.x + dx / L * R, y1 = a.y + dy / L * R, x2 = b.x - dx / L * (R + (e.dir || g.directed ? 3 : 0)), y2 = b.y - dy / L * (R + (e.dir || g.directed ? 3 : 0));
      const mx = (a.x + b.x) / 2 + nx * off, my = (a.y + b.y) / 2 + ny * off;
      const cls = 'g-edge ' + ((f.edge && (f.edge[key(e)] || (!(e.dir || g.directed) && f.edge[e.v + '-' + e.u]))) || '');
      const p = sv('path', { d: off ? `M${x1},${y1} Q${mx},${my} ${x2},${y2}` : `M${x1},${y1} L${x2},${y2}`, class: cls.trim() });
      if (e.dir || g.directed) p.setAttribute('marker-end', 'url(#a211arr-' + (/path|active/.test(cls) ? 'hot' : 'default') + ')');
      svg.appendChild(p);
      const lab = f.elabel && f.elabel[key(e)] !== undefined ? f.elabel[key(e)] : e.w;
      if (lab !== undefined && lab !== null) {
        const lx = off ? mx : (a.x + b.x) / 2 + nx * 11, ly = off ? my : (a.y + b.y) / 2 + ny * 11;
        const t = String(lab), wbg = 7 * t.length + 6;
        svg.appendChild(sv('rect', { x: lx - wbg / 2, y: ly - 9, width: wbg, height: 17, rx: 3, class: 'g-wbg' }));
        svg.appendChild(sv('text', { x: lx, y: ly + 4, 'text-anchor': 'middle', class: 'g-wlabel' }, t));
      }
    });
    Object.entries(g.nodes).forEach(([id, n]) => {
      const gr = sv('g', { class: 'g-node ' + ((f.node && f.node[id]) || ''), transform: `translate(${n.x},${n.y})` });
      gr.appendChild(sv('circle', { r: R }));
      gr.appendChild(sv('text', { class: 'key' }, n.label || id));
      if (n.name) {   // full name beside the node: anchor 'end' = left side
        const left = n.anchor === 'end';
        gr.appendChild(sv('text', { class: 'gname', x: left ? -(R + 7) : R + 7, y: 1, style: 'text-anchor:' + (left ? 'end' : 'start') }, n.name));
      }
      const meta = f.meta && f.meta[id];
      if (meta !== undefined && meta !== null && meta !== '') gr.appendChild(sv('text', { class: 'meta', y: -(R + 7) }, String(meta)));
      svg.appendChild(gr);
    });
    host.replaceChildren(svg);
  };

  /* ---------- panel registry ----------
     dNN.js files register builders: A211.panels['d01-insertion'] = (root) => {...}
     The notebook loader appends <script>A211.start('d01-insertion')</script>. */
  A211.panels = A211.panels || {};
  A211.start = function (name) {
    const build = A211.panels[name];
    const root = document.getElementById(name);
    if (!root) return;
    if (!build) { root.insertAdjacentHTML('beforeend', '<div class="status">panel not found: ' + A211.esc(name) + '</div>'); return; }
    A211.mount(name, build);
    A211.fitFrame();
  };

  /* Resize the hosting iframe (srcdoc frames share the notebook's origin). */
  A211.fitFrame = function () {
    let fe = null;
    try { fe = window.frameElement; } catch (e) { return; }
    if (!fe) return;
    // measure the body itself: documentElement.scrollHeight is never smaller than the
    // iframe, so using it made the frame grow by 4px on every resize
    const fit = () => {
      const b = document.body, cs = getComputedStyle(b);
      const h = b.getBoundingClientRect().height + parseFloat(cs.marginTop) + parseFloat(cs.marginBottom);
      fe.style.height = Math.ceil(h + 4) + 'px';
    };
    fit();
    if (window.ResizeObserver) new ResizeObserver(fit).observe(document.body);
  };

  /* ---------- mount ---------- */
  A211.mount = function (rootId, build) {
    const root = document.getElementById(rootId);
    if (!root || root.dataset.ready) return;
    root.dataset.ready = '1';
    build(root);
  };
})();
