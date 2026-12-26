// Interactive picture for OAMD-2026-0009. Plain JavaScript, no library, no network.
// Usage: import { mount } from "./demo.js"; mount(document.querySelector("#demo"));

const SVG = "http://www.w3.org/2000/svg";

const CSS = `
:host { display: block; font: 400 16px/1.45 Inter, system-ui, sans-serif;
  --page: #ffffff; --ink: #14181d; --grey: #5b6470; --rule: #d5d9de; --mute: #a9b0b8;
  --blue: #2f57a6; --orange: #d2703a; --accent: #24468f; color: var(--ink); }
@media (prefers-color-scheme: dark) { :host { --page: #111317; --ink: #eceef0; --grey: #a3abb5;
  --rule: #333940; --mute: #69727d; --blue: #5f8ce0; --orange: #d9783f; --accent: #9db8f0; } }
* { box-sizing: border-box; }
.controls { display: flex; flex-wrap: wrap; gap: 12px 24px; align-items: end; margin-bottom: 16px; }
label, .group { display: grid; gap: 4px; font-size: 14px; color: var(--grey); }
.row { display: flex; }
select, button { font: inherit; font-size: 16px; min-height: 40px; padding: 6px 12px;
  color: var(--ink); background: var(--page); border: 1px solid var(--mute); }
select { border-radius: 6px; }
button { cursor: pointer; border-right-width: 0; }
button:first-child { border-radius: 6px 0 0 6px; }
button:last-child { border-radius: 0 6px 6px 0; border-right-width: 1px; }
button[aria-pressed="true"] { background: var(--ink); color: var(--page); border-color: var(--ink); }
:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.views { display: flex; flex-wrap: wrap; gap: 16px 32px; }
.views > div { flex: 1 1 300px; min-width: 0; max-width: 440px; }
svg { display: block; width: 100%; height: auto; }
svg text { fill: var(--ink); font-size: 15px; }
svg text.quiet { fill: var(--grey); }
input[type="range"] { width: 100%; height: 28px; margin: 0; accent-color: var(--accent); }
.hit { cursor: pointer; }
output { display: block; margin-top: 12px; min-height: 3em; }
strong { font-weight: 600; font-variant-numeric: tabular-nums; }
`;

const gcd = (a, b) => (b ? gcd(b, a % b) : a);

/** The step r of the theorem and the smallest possible worst error. */
export function optimum(n, L) {
  const g = gcd(L, n);
  if (g > 1) return { value: L / n, angles: Array.from({ length: n }, (_, j) => (Math.PI * j) / g) };
  let r = 1;
  while ((r * L) % n !== 1 && (r * L) % n !== n - 1) r += 1;
  return {
    value: (L + Math.sin(Math.PI / n) / Math.sin((r * Math.PI) / n)) / n,
    angles: Array.from({ length: n }, (_, j) => (Math.PI * r * j) / n),
  };
}

/** Half-axes and direction of the error ellipse for the burst of L readings from `start`. */
export function burstError(angles, L, start) {
  const n = angles.length;
  let re = 0, im = 0;
  for (let k = 0; k < L; k += 1) {
    const a = 2 * angles[(start + k) % n];
    re += Math.cos(a);
    im += Math.sin(a);
  }
  const w = Math.hypot(re, im);
  return { large: (L + w) / n, small: (L - w) / n, angle: w < 1e-9 ? 0 : Math.atan2(im, re) / 2 };
}

function shuffled(list) {
  const out = list.slice();
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = Math.floor(Math.random() * (i + 1));
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
}

function element(parent, name, attributes = {}, text) {
  const node = document.createElementNS(SVG, name);
  for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
  if (text !== undefined) node.textContent = text;
  parent.append(node);
  return node;
}

export function mount(target) {
  const host = document.createElement("div");
  target.replaceChildren(host);
  const root = host.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  root.innerHTML = `
    <div class="controls">
      <label>Readings n <select id="n"></select></label>
      <label>Lost in a row L <select id="l"></select></label>
      <div class="group" role="group" aria-label="Order of the directions"><span>Order</span>
        <div class="row"><button data-order="angle">By angle</button><button
          data-order="best">Best</button><button data-order="shuffle">Shuffle</button></div></div>
    </div>
    <div class="views">
      <div><svg id="disc" viewBox="0 0 400 400" role="img"
        aria-label="Directions of the readings, the lost ones marked, with the error ellipse"></svg></div>
      <div><svg id="bars" viewBox="0 0 400 300" role="img"
        aria-label="Error for every position of the burst"></svg>
        <label>First lost reading <input id="start" type="range" min="1" step="1"></label>
        <output aria-live="polite"></output></div>
    </div>`;
  const find = (selector) => root.querySelector(selector);
  const state = { n: 7, L: 3, order: "angle", start: 0, angles: [] };

  function options(select, from, to, value) {
    select.replaceChildren(...Array.from({ length: to - from + 1 }, (_, i) => {
      const option = document.createElement("option");
      option.value = option.textContent = String(from + i);
      option.selected = from + i === value;
      return option;
    }));
  }

  function arrange() {
    const lines = Array.from({ length: state.n }, (_, j) => (Math.PI * j) / state.n);
    if (state.order === "best") state.angles = optimum(state.n, state.L).angles;
    else state.angles = state.order === "angle" ? lines : shuffled(lines);
    state.start = Math.min(state.start, state.n - 1);
    options(find("#n"), 3, 12, state.n);
    options(find("#l"), 1, state.n - 1, state.L);
    find("#start").max = String(state.n);
    draw();
  }

  function drawDisc(lost, now) {
    const svg = find("#disc");
    svg.replaceChildren();
    const c = 200, r = 160;
    element(svg, "circle", { cx: c, cy: c, r, fill: "none", stroke: "var(--rule)", "stroke-width": 2 });
    // Readings that share a line get one common label at its upper end.
    const labels = new Map();
    state.angles.forEach((raw, j) => {
      const a = ((raw % Math.PI) + Math.PI) % Math.PI;
      const key = Math.round((a / Math.PI) * 1e6) % 1e6;
      if (!labels.has(key)) labels.set(key, { a: key === 0 ? 0 : a, list: [] });
      labels.get(key).list.push(j);
    });
    for (const { a, list } of labels.values()) {
      const dx = r * Math.cos(a), dy = r * Math.sin(a), hit = list.some((j) => lost.has(j));
      element(svg, "line", { x1: c - dx, y1: c + dy, x2: c + dx, y2: c - dy, "stroke-linecap": "round",
        stroke: hit ? "var(--orange)" : "var(--mute)", "stroke-width": hit ? 4 : 1.5 });
      // Several numbers stand in a column beside a flat line and in a row above a steep one.
      const many = list.length > 1, column = many && Math.abs(dy) < 0.35 * r;
      const x = c + dx * (many ? 1.06 : 1.12);
      const y = c - dy * 1.12 + 5 - (column ? 9 * (list.length - 1) : 0);
      const text = element(svg, "text", { x, y,
        "text-anchor": !many || Math.abs(dx) < 20 ? "middle" : dx > 0 ? "start" : "end" });
      list.forEach((j, i) => {
        const span = element(text, "tspan", { "font-weight": lost.has(j) ? 700 : 400,
          fill: lost.has(j) ? "var(--ink)" : "var(--grey)" }, String(j + 1));
        if (i && column) { span.setAttribute("x", x); span.setAttribute("dy", 18); }
        else if (i) span.before(" ");
      });
    }
    element(svg, "ellipse", { cx: c, cy: c, rx: now.large * r, ry: Math.max(now.small * r, 0.5),
      transform: `rotate(${(-now.angle * 180) / Math.PI} ${c} ${c})`, fill: "var(--blue)",
      "fill-opacity": 0.2, stroke: "var(--blue)", "stroke-width": 3 });
    element(svg, "text", { x: 200, y: 392, "text-anchor": "middle", class: "quiet" },
      "grey circle: signals · blue: their errors");
  }

  function drawBars(errors, best) {
    const svg = find("#bars");
    svg.replaceChildren();
    const left = 14, right = 386, base = 270, top = 60, slot = (right - left) / state.n;
    const y = (v) => base - (base - top) * v;
    element(svg, "text", { x: left, y: 20 }, "Error by first lost reading");
    element(svg, "line", { x1: left, x2: right, y1: base, y2: base, stroke: "var(--rule)" });
    errors.forEach((value, j) => {
      const width = Math.min(24, slot - 6), x = left + slot * (j + 0.5), here = j === state.start;
      element(svg, "path", { d: `M${x - width / 2} ${base}V${y(value) + 4}q0 -4 4 -4h${width - 8}`
        + `q4 0 4 4V${base}Z`, fill: here ? "var(--blue)" : "var(--mute)" });
      element(svg, "text", { x, y: base + 20, "text-anchor": "middle", class: here ? "" : "quiet",
        "font-weight": here ? 700 : 400 }, String(j + 1));
      const hit = element(svg, "rect", { x: x - slot / 2, y: top, width: slot, height: base - top + 26,
        fill: "transparent", class: "hit", tabindex: "-1" });   // the slider "start" does the same by keyboard
      hit.addEventListener("click", () => { state.start = j; draw(); });
    });
    element(svg, "line", { x1: left, x2: right, y1: y(best), y2: y(best), stroke: "var(--ink)",
      "stroke-width": 1.5, "stroke-dasharray": "6 4" });
    element(svg, "text", { x: left, y: 40, class: "quiet" },
      `dashed: best for equal strengths, ${best.toFixed(3)}`);
  }

  function draw() {
    const { n, L, start, angles } = state;
    const lost = new Set(Array.from({ length: L }, (_, k) => (start + k) % n));
    const now = burstError(angles, L, start);
    const errors = angles.map((_, j) => burstError(angles, L, j).large);
    const worst = Math.max(...errors), best = optimum(n, L).value;
    drawDisc(lost, now);
    drawBars(errors, best);
    find("#start").value = String(start + 1);
    find("#start").setAttribute("aria-valuetext", `reading ${start + 1}`);
    root.querySelectorAll("button").forEach((b) =>
      b.setAttribute("aria-pressed", String(b.dataset.order === state.order)));
    find("output").innerHTML = `This burst: <strong>${now.large.toFixed(3)}</strong>. `
      + `Worst burst in this order: <strong>${worst.toFixed(3)}</strong>`
      + (worst < best + 1e-9 ? ", the best possible." : `, above the best possible <strong>${best.toFixed(3)}</strong>.`);
  }

  find("#n").addEventListener("change", (event) => {
    state.n = Number(event.target.value);
    state.L = Math.min(state.L, state.n - 1);
    arrange();
  });
  find("#l").addEventListener("change", (event) => { state.L = Number(event.target.value); arrange(); });
  find("#start").addEventListener("input", (event) => { state.start = Number(event.target.value) - 1; draw(); });
  root.querySelectorAll("button").forEach((button) => {
    button.type = "button";
    button.addEventListener("click", () => { state.order = button.dataset.order; arrange(); });
  });
  arrange();
}
