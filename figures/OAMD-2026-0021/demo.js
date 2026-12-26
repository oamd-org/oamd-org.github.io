// Interactive picture for OAMD-2026-0021: Polyak's heavy ball in exact rational arithmetic.
//
//   import { mount } from "./demo.js";
//   mount(document.querySelector("#demo"));
//
// The function is the worked example of the study: mu = 1/25, L = 1, step size 25/9, momentum 4/9.
// Every run except the one marked "rounded" uses fractions of whole numbers of any length (BigInt),
// so nothing is rounded before a point is drawn. No library, no request, no storage.

const STEPS = 450;
const SVG = "http://www.w3.org/2000/svg";

// ---- exact fractions --------------------------------------------------------------------------
const abs = (n) => (n < 0n ? -n : n);
function gcd(a, b) {
  a = abs(a);
  b = abs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}
function frac(n, d = 1n) {
  n = BigInt(n);
  d = BigInt(d);
  const g = gcd(n, d) || 1n;
  return d < 0n ? { n: -n / g, d: -d / g } : { n: n / g, d: d / g };
}
// denominators stay positive; a sum or product is reduced once per step, by tidy
const add = (a, b) => ({ n: a.n * b.d + b.n * a.d, d: a.d * b.d });
const sub = (a, b) => ({ n: a.n * b.d - b.n * a.d, d: a.d * b.d });
const mul = (a, b) => ({ n: a.n * b.n, d: a.d * b.d });
const tidy = (a) => frac(a.n, a.d);
const atMost = (a, b) => a.n * b.d <= b.n * a.d;
const toNumber = (a) => Number((a.n * 10n ** 15n) / a.d) / 1e15;
// decimal digits, cut and not rounded; an ellipsis says that more digits follow
function toText(a, digits) {
  const scaled = abs(a.n) * 10n ** BigInt(digits);
  const s = String(scaled / a.d).padStart(digits + 1, "0");
  const more = scaled % a.d !== 0n;
  const tail = more ? `.${s.slice(-digits)}…` : `.${s.slice(-digits)}`.replace(/\.?0+$/, "");
  return (a.n < 0n ? "−" : "") + s.slice(0, -digits) + tail;
}

// ---- the function: its derivative is linear between these points ------------------------------
const KNOTS = [[-5, -129, 25], [0, -124, 25], [16, 253, 25], [32, 1567, 75], [124, 306, 5]]
  .map(([x, n, d]) => [frac(x), frac(n, d)]);
const SLOPES = [[38, 41], [1, 25], [377, 400], [101, 150], [3023, 6900]].map(([n, d]) => frac(n, d));
const GAMMA = frac(25, 9);
const BETA = frac(4, 9);
const LOWEST = 1984 / 377;

const EXACT = { add, sub, mul, atMost, tidy, of: (q) => q };
const ROUNDED = {
  add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b,
  atMost: (a, b) => a <= b, tidy: (a) => a, of: toNumber,
};

function slopeAt(x, A) {
  let i = 0; // index of the piece: 0 is left of -5, 4 is right of 32
  while (i < 4 && !A.atMost(x, A.of(KNOTS[i][0]))) i += 1;
  const k = KNOTS[Math.max(i - 1, 0)];
  return A.add(A.of(k[1]), A.mul(A.of(SLOPES[i]), A.sub(x, A.of(k[0]))));
}

function run(start, A) {
  const x = [A.of(start)];
  let before = x[0]; // at rest: the point before the start is the start
  for (let t = 0; t < STEPS; t += 1) {
    const now = x[t];
    const pull = A.mul(A.of(GAMMA), slopeAt(now, A));
    const push = A.mul(A.of(BETA), A.sub(now, before));
    x.push(A.tidy(A.add(A.sub(now, pull), push)));
    before = now;
  }
  return x;
}

// height of the valley above its lowest point, for drawing only
function height(x) {
  const cuts = [LOWEST, ...KNOTS.map((k) => toNumber(k[0])).filter((k) => (k - LOWEST) * (k - x) < 0), x]
    .sort((a, b) => (x < LOWEST ? b - a : a - b));
  let sum = 0;
  for (let i = 1; i < cuts.length; i += 1) {
    sum += ((cuts[i] - cuts[i - 1]) * (slopeAt(cuts[i], ROUNDED) + slopeAt(cuts[i - 1], ROUNDED))) / 2;
  }
  return sum;
}

const tiny = (k) => add(frac(124), frac(1, 10n ** BigInt(k)));
const STARTS = [
  { label: "124", start: frac(124), arithmetic: EXACT },
  { label: "124 + 10", power: "−3", start: tiny(3), arithmetic: EXACT },
  { label: "124 + 10", power: "−20", start: tiny(20), arithmetic: EXACT },
  { label: "124, rounded", start: frac(124), arithmetic: ROUNDED },
];

// ---- page elements ----------------------------------------------------------------------------
const CSS = `
:host { display: block; container-type: inline-size; }
.box { --ink: #14181d; --grey: #5b6470; --rule: #cfd5dc; --page: #ffffff; --blue: #2f57a6;
  --orange: #d2703a; --accent: #24468f; color: var(--ink); max-width: 720px;
  font: 400 1rem/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) {
  .box { --ink: #eceef0; --grey: #a3abb5; --rule: #3a424c; --page: #111317; --blue: #5f8ce0;
    --orange: #d9783f; --accent: #9db8f0; } }
svg { display: block; width: 100%; height: auto; }
svg text { font-size: 16px; fill: var(--grey); }
@container (min-width: 560px) { svg text { font-size: 12px; } }
fieldset { border: 0; margin: 0 0 .5rem; padding: 0; display: flex; flex-wrap: wrap; gap: .25rem 1.25rem; }
legend { padding: 0; margin-bottom: .25rem; font-weight: 600; }
label { display: inline-flex; align-items: center; gap: .4rem; min-height: 2rem; cursor: pointer; }
input { accent-color: var(--accent); margin: 0; }
sup { font-size: .72em; line-height: 0; }
.row { display: flex; flex-wrap: wrap; align-items: center; gap: .5rem .75rem; margin-top: .5rem; }
.slide { flex: 1 1 11rem; }
.slide input { width: 100%; }
button { font: inherit; color: var(--ink); background: none; border: 1px solid var(--grey);
  border-radius: 6px; padding: .3rem .85rem; min-width: 5rem; cursor: pointer; }
button:hover { border-color: var(--accent); color: var(--accent); }
button:focus-visible, input:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
.say { margin: .6rem 0 0; min-height: 4.5em; font-variant-numeric: tabular-nums; }
.say b { font-weight: 600; }
.valley { fill: none; stroke: var(--blue); stroke-width: 3; stroke-linecap: round; stroke-linejoin: round; }
.hop { fill: none; stroke: var(--orange); stroke-width: 2; stroke-linecap: round; }
.ball { fill: var(--orange); stroke: var(--page); stroke-width: 2; }
.low { fill: var(--page); stroke: var(--ink); stroke-width: 2; }
.rule { stroke: var(--rule); stroke-width: 1; }
.lowline { stroke: var(--grey); stroke-width: 1.5; stroke-dasharray: 6 4; }
.dots { fill: none; stroke: var(--orange); stroke-width: 3.6; stroke-linecap: round; }
.now { stroke: var(--ink); stroke-width: 1; }
`;

function node(tag, attributes = {}, parent = null, text = "") {
  const svg = ["svg", "path", "circle", "line", "text", "title"].includes(tag);
  const e = svg ? document.createElementNS(SVG, tag) : document.createElement(tag);
  for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v);
  if (text) e.textContent = text;
  if (parent) parent.append(e);
  return e;
}

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  root.replaceChildren();
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  const box = node("div", { class: "box" }, root);

  // choices
  const set = node("fieldset", {}, box);
  node("legend", {}, set, "Start at rest at");
  const radios = STARTS.map((s, i) => {
    const label = node("label", {}, set);
    const input = node("input", { type: "radio", name: "start", value: String(i) }, label);
    const words = node("span", {}, label, s.label);
    if (s.power) node("sup", {}, words, s.power);
    input.checked = i === 0;
    input.addEventListener("change", () => choose(i));
    return input;
  });

  // the valley, x from -15.5 to 27
  const VX = (x) => 176 + 11 * x;
  const VY = (h) => 236 - 1.16 * h;
  const valley = node("svg", { viewBox: "0 0 480 262", role: "img" }, box);
  node("title", {}, valley, "The valley and the last three hops of the run");
  const line = [];
  for (let x = -15.5; x <= 27; x += 0.25) line.push(`${VX(x).toFixed(1)} ${VY(height(x)).toFixed(1)}`);
  node("path", { class: "valley", d: "M" + line.join("L") }, valley);
  node("circle", { class: "low", cx: VX(LOWEST), cy: VY(0), r: 5 }, valley);
  node("text", { x: VX(LOWEST), y: 258, "text-anchor": "middle" }, valley, "lowest point");
  const hops = [0.25, 0.5, 1].map((o) => node("path", { class: "hop", "stroke-opacity": o }, valley));
  const ball = node("circle", { class: "ball", r: 9 }, valley);

  // position against step
  const SX = (t) => 44 + (426 * t) / STEPS;
  const SY = (x) => 128 - 4 * x;
  const strip = node("svg", { viewBox: "0 0 480 194", role: "img" }, box);
  node("title", {}, strip, "Position of the ball at every step");
  for (const x of [16, 0, -5]) {
    node("line", { class: "rule", x1: 44, x2: 470, y1: SY(x), y2: SY(x) }, strip);
    node("text", { x: 36, y: SY(x) + (x === 0 ? 2 : x < 0 ? 11 : 5), "text-anchor": "end" }, strip,
      String(x).replace("-", "−"));
  }
  node("line", { class: "lowline", x1: 44, x2: 470, y1: SY(LOWEST), y2: SY(LOWEST) }, strip);
  const now = node("line", { class: "now", y1: 8, y2: 166 }, strip);
  const dots = node("path", { class: "dots" }, strip);
  for (const t of [0, 150, 300, 450]) {
    node("text", { x: SX(t), y: 188, "text-anchor": t === 0 ? "start" : t === STEPS ? "end" : "middle" },
      strip, t === 0 ? "step 0" : String(t));
  }

  // controls
  const row = node("div", { class: "row" }, box);
  const play = node("button", { type: "button" }, row, "Play");
  const next = node("button", { type: "button" }, row, "One step");
  const slide = node("label", { class: "slide" }, row);
  const slider = node("input", { type: "range", min: 0, max: STEPS, step: 1, "aria-label": "Step" }, slide);
  const say = node("p", { class: "say", "aria-live": "polite" }, box);

  // state
  const cache = new Map();
  let which = 0;
  let step = STEPS;
  let timer = 0;

  function points() {
    if (!cache.has(which)) {
      const s = STARTS[which];
      const x = run(s.start, s.arithmetic);
      cache.set(which, { x, y: s.arithmetic === EXACT ? x.map(toNumber) : x });
    }
    return cache.get(which);
  }

  function draw() {
    const { x, y } = points();
    const inside = (v) => v > -15.5 && v < 27;
    let d = "";
    for (let t = 0; t <= step; t += 1) {
      if (y[t] > -11.5 && y[t] < 31) d += `M${SX(t).toFixed(1)} ${SY(y[t]).toFixed(1)}h0`;
    }
    dots.setAttribute("d", d);
    now.setAttribute("x1", SX(step));
    now.setAttribute("x2", SX(step));
    hops.forEach((path, i) => {
      const t = step - 2 + i;
      const show = t >= 1 && inside(y[t]) && inside(y[t - 1]);
      if (!show) return path.setAttribute("d", "");
      const [a, b] = [y[t - 1], y[t]];
      const lift = 14 + 7 * Math.abs(b - a);
      const [ya, yb] = [VY(height(a)), VY(height(b))];
      return path.setAttribute("d", `M${VX(a)} ${ya}Q${VX((a + b) / 2)} ${(ya + yb) / 2 - lift} ${VX(b)} ${yb}`);
    });
    const v = Math.min(Math.max(y[step], -14.5), 26); // at the rim while it is outside
    ball.setAttribute("cx", VX(v));
    ball.setAttribute("cy", VY(height(v)));
    slider.value = String(step);
    say.replaceChildren();
    const exact = STARTS[which].arithmetic === EXACT;
    const value = exact ? toText(x[step], 22) : String(y[step]).replace("-", "−");
    node("b", {}, say, `Step ${step}: `);
    say.append(`x = ${value}`);
    node("br", {}, say);
    const gap = Math.abs(y[step] - LOWEST);
    say.append(inside(y[step])
      ? (gap < 0.01 ? "Less than 0.01 from the lowest point." : `${gap.toFixed(2)} away from the lowest point.`)
      : "The ball is outside the picture.");
    if (exact && which === 0 && step === STEPS) say.append(" It will hop like this forever.");
  }

  function stop() {
    clearInterval(timer);
    timer = 0;
    play.textContent = "Play";
    say.setAttribute("aria-live", "polite");
    draw();
  }

  function choose(i) {
    which = i;
    draw();
  }

  play.addEventListener("click", () => {
    if (timer) return stop();
    if (step >= STEPS) step = 0;
    play.textContent = "Pause";
    say.setAttribute("aria-live", "off");
    // one step at a time at first, faster once the run has settled; slower and even for reduced motion
    const calm = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
    let tick = 0;
    timer = setInterval(() => {
      tick += 1;
      if (!element.isConnected) return stop();
      if (calm) {
        if (tick % 8 === 0) step += 1;
      } else if (step < 18) {
        if (tick % 4 === 0) step += 1;
      } else step += 1;
      if (step >= STEPS) {
        step = STEPS;
        return stop();
      }
      return draw();
    }, 100);
    return draw();
  });
  next.addEventListener("click", () => {
    step = step >= STEPS ? 0 : step + 1;
    if (timer) stop();
    else draw();
  });
  slider.addEventListener("input", () => {
    step = Number(slider.value);
    if (timer) stop();
    else draw();
  });
  radios[0].checked = true;
  draw();
  return { unmount: () => { clearInterval(timer); root.replaceChildren(); } };
}

export { run, STARTS, STEPS, toText };
