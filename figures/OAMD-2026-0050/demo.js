// Two delayed reactions, together or in turns: an interactive companion to OAMD-2026-0050.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.
//
// The equation is x'(t) = -a1(t) x(h1(t)) - a2(t) x(h2(t)), with x = 1 before time 0.
// The load at time t is the integral of a1 over [h1(t), t] plus the integral of a2 over [h2(t), t].
// Together: constant strengths a1, a2 and constant delays d1, d2. Then the load is a1 d1 + a2 d2 = M.
// In turns: one reaction acts at a time, with its strength a1 or a2; the other has strength 0 and adds no load.
// The delays vary and exceed d1 and d2, which only set M here. The load stays <= M, strength times delay does not.

const SPAN = 24, TOP = 2.4;                              // the picture shows 0 <= t <= SPAN and |x| <= TOP
const show = x => String(Number(x.toPrecision(4)));

/** The exact limit for two terms: (1 + s^2) / 2 with 3s^4 - 8s^3 - 18s^2 + 11 = 0 and 0 < s < 1 (Theorem 2). */
export const LIMIT = (() => {
  let low = 0, high = 1;
  for (let k = 0; k < 60; k += 1) {
    const s = (low + high) / 2;
    if (((3 * s - 8) * s - 18) * s * s + 11 > 0) low = s; else high = s;
  }
  return (1 + low * low) / 2;
})();

/** Values x(0), x(h), x(2h), ... with constant strengths and with delays d[j] * h, where d[j] >= 1 is whole.
 *  Trapezoidal rule. All kinks of the solution lie on the grid, so the error is of order h^2. */
export function constant(a, d, h, steps) {
  const x = [1], past = k => (k <= 0 ? 1 : x[k]);
  for (let k = 0; k < steps; k += 1) {
    let slope = 0;
    for (let j = 0; j < a.length; j += 1) slope += a[j] * (past(k - d[j]) + past(k + 1 - d[j]));
    x.push(x[k] - h / 2 * slope);
  }
  return x;
}

/** Do all solutions with constant strengths and delays die out? Counts the roots of
 *  s + a1 exp(-s d1) + a2 exp(-s d2) with positive real part by the turning of its value along s = iw. */
export function settles([a1, a2], [d1, d2]) {
  const at = w => [a1 * Math.cos(w * d1) + a2 * Math.cos(w * d2), w - a1 * Math.sin(w * d1) - a2 * Math.sin(w * d2)];
  let turn = 0, [u, v] = at(0);
  for (let k = 1; k <= 8000; k += 1) {
    const [p, q] = at(k * (a1 + a2) / 200);              // up to 40 (a1 + a2): there the value is nearly iw
    turn += Math.atan2(u * q - v * p, u * p + v * q);
    [u, v] = [p, q];
  }
  return turn > 0;                                       // +pi/2 without such roots, at most -pi/2 otherwise
}

/** One round of the study's construction (Section 8) for load M, as a function of the used-up strength u.
 *  Reaction 1 follows phi' = -phi(u - M) to its first zero z; reaction 2 acts for M and looks back to the start;
 *  reaction 1 acts for M again. A round ends at -q times its start. For small M there is no zero, or a very late
 *  one; then reaction 1 hands over at u = 6. */
export function round(M) {
  const n = 400, h = M / n, phi = constant([1], [n], h, Math.ceil(6 / h) + n + 1);
  const value = u => { const k = Math.min(phi.length - 2, Math.floor(u / h)); return phi[k] + (u / h - k) * (phi[k + 1] - phi[k]); };
  const k = phi.findIndex(x => x <= 0);
  const z = k < 0 || k * h > 6 ? 6 : h * (k - 1 + phi[k - 1] / (phi[k - 1] - phi[k]));
  const x = u => (u <= z ? value(u) : u <= z + M ? value(z) - (u - z) : value(u - M) - M);
  return { z, x, q: M - value(z + M) };
}

/** The solution with turns: x(t), and who acts when. */
export function turns([a1, a2], M) {
  const { z, x, q } = round(M), first = z / a1, second = first + M / a2, length = second + M / a1;
  const at = t => {
    const turn = Math.floor(t / length), r = t - turn * length;
    const u = r < first ? r * a1 : r < second ? z + (r - first) * a2 : z + M + (r - second) * a1;
    return (-q) ** turn * x(u);
  };
  return { at, q, first, second, length };
}

const CSS = `
:host { display: block; color-scheme: light dark; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8;
  --accent:#24468f; --on:#fff; --blue:#2f57a6; --orange:#d2703a; color: var(--ink);
  font: 400 16px/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) { :host { --page:#111317; --ink:#eceef0; --grey:#a3abb5; --open:#20262d;
  --line:#3a434d; --accent:#9db8f0; --on:#111317; --blue:#5f8ce0; --orange:#d9783f; } }
* { box-sizing: border-box; }
.wrap { max-width: 720px; margin: 0 auto; }
.bar { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin: 0 0 16px; }
.bar button { font: inherit; font-weight: 500; font-size: 15px; min-height: 40px; padding: 0 14px; border-radius: 8px;
  border: 1px solid var(--line); background: transparent; color: var(--ink); cursor: pointer; }
.bar button:hover { border-color: var(--grey); }
.bar button.main { background: var(--accent); border-color: var(--accent); color: var(--on); min-width: 176px; }
.bar button:focus-visible, input:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.sliders { display: grid; grid-template-columns: minmax(0, 1fr) minmax(0, 1fr); gap: 0 32px; }
fieldset { border: 0; margin: 0; padding: 0; min-width: 0; }
legend { padding: 0; font-weight: 600; font-size: 15px; display: flex; align-items: center; gap: 8px; }
legend i { width: 18px; height: 10px; border-radius: 3px; background: var(--c); }
.one { --c: var(--blue); } .other { --c: var(--orange); }
label { display: grid; grid-template-columns: 64px minmax(0, 1fr) 36px; align-items: center; gap: 8px; font-size: 15px; color: var(--grey); }
input { width: 100%; height: 40px; margin: 0; appearance: none; -webkit-appearance: none; background: none; cursor: pointer; border-radius: 8px; touch-action: pan-y; }
input::-moz-range-track { height: 6px; border-radius: 3px; background: linear-gradient(to right, var(--c) var(--p), var(--open) var(--p)); }
input::-webkit-slider-runnable-track { height: 6px; border-radius: 3px; background: linear-gradient(to right, var(--c) var(--p), var(--open) var(--p)); }
input::-moz-range-thumb { width: 22px; height: 22px; border-radius: 50%; border: 3px solid var(--page); background: var(--ink); box-sizing: border-box; }
input::-webkit-slider-thumb { -webkit-appearance: none; margin-top: -8px; width: 22px; height: 22px; border-radius: 50%; border: 3px solid var(--page); background: var(--ink); box-sizing: border-box; }
output { color: var(--ink); text-align: right; font-variant-numeric: tabular-nums; }
.load { margin: 12px 0 0; font-size: 15px; line-height: 24px; } .load b { font-weight: 600; } .load span { display: block; color: var(--grey); min-height: 24px; }
.meter { position: relative; height: 8px; margin: 8px 0 0; border-radius: 4px; background: var(--open); }
.meter i { position: absolute; inset: 0 auto 0 0; width: calc(var(--w) * 100%); border-radius: 4px; background: var(--grey); }
.meter u { position: absolute; top: -5px; bottom: -5px; left: calc(var(--w) * 100% - 1px); width: 2px; background: var(--ink); box-shadow: 0 0 0 2px var(--page); }
.limit { font-size: 14px; line-height: 20px; height: 20px; margin: 6px 0 12px; position: relative; }
.limit span { position: absolute; left: calc(var(--w) * 100%); transform: translateX(-50%); white-space: nowrap; }
svg { display: block; width: 100%; height: 276px; overflow: visible; }
svg text { font-size: 14px; fill: var(--grey); }
.grid { stroke: var(--open); stroke-width: 1; } .zero { stroke: var(--grey); stroke-width: 1; }
.curve { fill: none; stroke: var(--ink); stroke-width: 2; stroke-linejoin: round; stroke-linecap: round; }
.acts1 { fill: var(--blue); } .acts2 { fill: var(--orange); }
.status { margin: 12px 0 0; min-height: 4.5em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
.key { font-size: 14px; color: var(--grey); margin: 8px 0 0; }
@media (max-width: 800px) { .load span { min-height: 48px; } }
@media (max-width: 480px) { .sliders { grid-template-columns: minmax(0, 1fr); gap: 4px; } .load span { min-height: 72px; } .status { min-height: 7.6em; } }
`;

const START = { a: [1, 1], d: [.4, .4] };

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  const slider = (j, kind, name, min, max, step) => `<label>${name}<input type="range" data-kind="${kind}" data-j="${j}" min="${min}" max="${max}" step="${step}" aria-label="Reaction ${j + 1}, ${name.toLowerCase()}"><output></output></label>`;
  root.innerHTML = `<div class="wrap">
    <div class="bar"><button type="button" class="main" data-do="switch"></button><button type="button" data-do="reset">Reset</button></div>
    <div class="sliders">${["one", "other"].map((c, j) => `<fieldset class="${c}"><legend><i></i>Reaction ${j + 1}</legend>${
      slider(j, "a", "Strength", .5, 1, .1)}${slider(j, "d", "Delay", .1, 1, .05)}</fieldset>`).join("")}</div>
    <p class="load"></p>
    <div class="meter" aria-hidden="true"><i></i><u></u></div>
    <p class="limit"><span>exact limit ${LIMIT.toFixed(4)}…</span></p>
    <svg role="img"></svg>
    <p class="status" role="status"></p>
    <p class="key">Curve: distance from the target. Bars below it: when each reaction acts. The curve is a numerical approximation; the limit is the one proved in the study.</p>
  </div>`;
  const $ = s => root.querySelector(s);
  const svg = $("svg"), inputs = [...root.querySelectorAll("input")], calm = matchMedia("(prefers-reduced-motion: reduce)");
  let now = structuredClone(START), inTurns = false, frame = 0, width = 0;
  $(".meter u").style.setProperty("--w", LIMIT / 2);
  $(".limit span").style.setProperty("--w", LIMIT / 2);

  function draw() {
    const { a, d } = now, load = a[0] * d[0] + a[1] * d[1], below = load < LIMIT;
    inputs.forEach(input => {
      const v = now[input.dataset.kind][input.dataset.j];
      input.value = v; input.nextElementSibling.textContent = show(v);
      const part = (v - input.min) / (input.max - input.min);
      input.style.setProperty("--p", `calc(11px + ${part} * (100% - 22px))`);
    });
    $(".main").textContent = inTurns ? "Let them act together" : "Let them take turns";
    $(".load").innerHTML = inTurns
      ? `<b>Load at most ${show(load)}</b><span>Resting costs no load. The delays vary and get longer than the sliders show; these only set the load.</span>`
      : `<b>Load ${show(load)}</b><span>Both act all the time, so the load is strength × delay, added up: ${show(a[0])} × ${show(d[0])} + ${show(a[1])} × ${show(d[1])}.</span>`;
    $(".meter i").style.setProperty("--w", load / 2);
    const run = inTurns ? turns(a, load) : null, stable = below || (!inTurns && settles(a, d));
    plot(run, a, d);
    const head = inTurns
      ? (stable ? `In turns, with load at most ${show(load)}: the quantity still settles.` : `In turns, with load at most ${show(load)}: the swings grow without end.`)
      : below ? `Load ${show(load)} is below the limit: the quantity settles.`
        : stable ? `Load ${show(load)} is above the limit, but with both acting together the quantity still settles.` : `Load ${show(load)}: even acting together, the swings grow without end.`;
    const tail = inTurns
      ? `Reaction 2 rests first and then reacts to old news: the value at the start of the round. Each round multiplies the swing by ${show(run.q)}.`
      : below ? `Below ${LIMIT.toFixed(4)} the theorem promises this, whether the two act together or in turns.`
        : stable ? "Above the limit, the load alone does not decide. Let them take turns and see." : "In turns it is no better.";
    $(".status").innerHTML = `<b>${head}</b><span>${tail}</span>`;
    svg.setAttribute("aria-label", `Curve over time. ${stable ? "It dies out." : "It swings more and more widely."}`);
  }

  function plot(run, a, d) {
    width = Math.max(240, svg.clientWidth || 640);
    const left = 28, high = 216, px = t => left + (width - left) * t / SPAN, py = x => high / 2 - x * high / 2 / TOP;
    let at = run?.at;
    if (!run) {
      const h = .005, x = constant(a, d.map(v => Math.round(v / h)), h, SPAN / h + 1);
      at = t => x[Math.round(t / h)];
    }
    const points = [];
    for (let k = 0; k <= 960; k += 1) {
      const t = k * SPAN / 960;
      points.push(`${px(t).toFixed(1)} ${py(Math.min(99, Math.max(-99, at(t)))).toFixed(1)}`);
    }
    const acts = [[], []];
    if (!run) acts.forEach(list => list.push([0, SPAN]));
    else {
      acts[0].push([0, run.first]);                      // the end of a round and the next start are one stretch
      for (let t = 0; t < SPAN; t += run.length) {
        acts[0].push([t + run.second, t + run.length + run.first]);
        acts[1].push([t + run.first, t + run.second]);
      }
    }
    const bars = acts.map((list, j) => list.filter(([s]) => s < SPAN).map(([s, e]) =>
      `<rect class="acts${j + 1}" x="${(px(s) + .5).toFixed(1)}" y="${high + 14 + 18 * j}" width="${Math.max(1, px(Math.min(e, SPAN)) - px(s) - 1).toFixed(1)}" height="10" rx="2"/>`).join("")).join("");
    svg.setAttribute("viewBox", `0 0 ${width} 276`);
    svg.innerHTML = `<defs><clipPath id="seen"><rect x="${left}" y="0" width="${width - left}" height="${high}"/></clipPath></defs>
      ${[-2, -1, 1, 2].map(v => `<path class="grid" d="M${left} ${py(v)}H${width}"/>`).join("")}<path class="zero" d="M${left} ${py(0)}H${width}"/>
      ${[-2, -1, 0, 1, 2].map(v => `<text x="${left - 8}" y="${py(v) + 5}" text-anchor="end">${String(v).replace("-", "−")}</text>`).join("")}
      <text x="${left - 8}" y="${high + 23}" text-anchor="end">1</text><text x="${left - 8}" y="${high + 42}" text-anchor="end">2</text>
      <text x="${width}" y="${high + 59}" text-anchor="end">time →</text>
      <g clip-path="url(#seen)"><path class="curve" d="M${points.join("L")}"/></g>${bars}`;
  }

  // After the main button the curve is drawn from left to right, once.
  function reveal() {
    cancelAnimationFrame(frame);
    if (calm.matches) return;
    const begin = performance.now(), full = width - 28;
    const step = time => {
      const part = Math.min(1, Math.max(0, (time - begin) / 1400)), window = svg.querySelector("#seen rect");
      if (window) window.setAttribute("width", Math.max(0, full * part));
      if (part < 1 && element.isConnected) frame = requestAnimationFrame(step);
    };
    frame = requestAnimationFrame(step);
  }

  root.addEventListener("input", e => {
    cancelAnimationFrame(frame);
    now[e.target.dataset.kind][e.target.dataset.j] = +e.target.value;
    draw();
  });
  root.addEventListener("click", e => {
    const act = e.target.closest("[data-do]")?.dataset.do;
    if (!act) return;
    cancelAnimationFrame(frame);
    if (act === "switch") { inTurns = !inTurns; draw(); reveal(); }
    else { now = structuredClone(START); inTurns = false; draw(); }
  });
  draw();
  new ResizeObserver(() => { if (Math.abs(svg.clientWidth - width) > 1) { cancelAnimationFrame(frame); draw(); } }).observe(svg);
}
