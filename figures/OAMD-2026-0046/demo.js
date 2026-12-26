// A number game with a hidden constant: an interactive companion to OAMD-2026-0046.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.

const SHOWN = 44, FULL = 13;                             // terms drawn; terms that eleven blocks of three cover
export const FIRST = [5, 2, 1, 3], WITNESS = [9, 10, 4, 0]; // Sections 4 and 5 of the study (the second one divided by 10)
const NAMES = ["First", "Second", "Third", "Fourth"];

/** The sequence: each new number is the largest of the last three and 0, minus the one before them. */
export function sequence(start, count = SHOWN) {
  const x = [...start];
  while (x.length < count) x.push(Math.max(...x.slice(-3), 0) - x[x.length - 4]);
  return x;
}
/** The highest level in a window: the level of three neighbours is their smallest number. */
export function level(x, from, length) {
  let best = -Infinity;
  for (let j = from; j + 2 < from + length; j += 1) best = Math.max(best, Math.min(x[j], x[j + 1], x[j + 2]));
  return best;
}
/** The two conserved quantities that were known before, at four neighbouring terms. */
export function known([x, y, z, w]) {
  const top = (...v) => Math.max(0, ...v);
  return [top(x, y, z, w) + top(-x) + top(-y) + top(-z) + top(-w),
    top(x, y, z, w, x + w) + top(x, y) + top(y, z) + top(z, w) - x - y - z - w];
}
const show = v => String(v).replace("-", "−");

const CSS = `
:host { display: block; color-scheme: light dark; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8; --bar:#aab3bd;
  --accent:#24468f; --on:#fff; --blue:#2f57a6; --wash:#f3f5f8; color: var(--ink);
  font: 400 16px/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) { :host { --page:#111317; --ink:#eceef0; --grey:#a3abb5; --open:#20262d; --bar:#5a6570;
  --line:#3a434d; --accent:#9db8f0; --on:#111317; --blue:#5f8ce0; --wash:#1a1f25; } }
* { box-sizing: border-box; }
.wrap { max-width: 720px; margin: 0 auto; }
.bar { display: flex; flex-wrap: wrap; gap: 10px 20px; align-items: center; justify-content: space-between; margin: 0 0 16px; }
.group { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
button { font: inherit; font-weight: 500; font-size: 15px; min-height: 40px; padding: 0 14px; border-radius: 8px;
  border: 1px solid var(--line); background: transparent; color: var(--ink); cursor: pointer; touch-action: manipulation; }
button:hover { border-color: var(--grey); }
button.main { background: var(--accent); border-color: var(--accent); color: var(--on); min-width: 122px; }
button:disabled { opacity: .45; cursor: default; }
.size { border: 0; margin: 0; padding: 0; display: flex; align-items: center; gap: 8px; }
.size legend, .size i { float: left; padding: 0; color: var(--grey); font-size: 15px; font-style: normal; }
.size label { position: relative; }
.size input { position: absolute; opacity: 0; inset: 0; width: 100%; height: 100%; margin: 0; cursor: pointer; }
.size span { display: grid; place-items: center; width: 36px; height: 36px; border-radius: 8px; border: 1px solid var(--line); font-weight: 500; font-size: 15px; }
.size input:checked + span { border: 2px solid var(--accent); }
button:focus-visible, .size input:focus-visible + span, .slide:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.start { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px 16px; }
.start > div { display: grid; grid-template-columns: 36px 1fr 36px; align-items: center; border: 1px solid var(--line); border-radius: 8px; }
.start button { border: 0; padding: 0; font-size: 18px; border-radius: 7px; color: var(--grey); }
.start button:hover { color: var(--ink); background: var(--open); }
.start output { text-align: center; font-weight: 600; font-variant-numeric: tabular-nums; }
h3 { font-size: 15px; font-weight: 600; margin: 0 0 8px; line-height: 1.4; }
.rule { margin: 8px 0 16px; font-size: 15px; color: var(--grey); min-height: 1.5em; } .rule b { color: var(--ink); font-weight: 600; }
svg { display: block; width: 100%; height: 232px; overflow: visible; cursor: grab; touch-action: pan-y; user-select: none; -webkit-user-select: none; }
svg text { font-size: 14px; fill: var(--ink); font-weight: 600; }
.frame { fill: var(--wash); stroke: var(--grey); stroke-width: 1.5; }
.zero { stroke: var(--grey); stroke-width: 1; }
.term { fill: var(--bar); } .term.in { fill: var(--grey); } .term.top { fill: var(--blue); }
.level { stroke: var(--ink); stroke-width: 1.5; stroke-dasharray: 6 4; }
.slide { display: block; width: 100%; height: 40px; margin: 0; appearance: none; -webkit-appearance: none; background: none; cursor: pointer; border-radius: 8px; touch-action: pan-y; }
.slide::-moz-range-track { height: 6px; border-radius: 3px; background: var(--open); }
.slide::-webkit-slider-runnable-track { height: 6px; border-radius: 3px; background: var(--open); }
.slide::-moz-range-thumb { width: 22px; height: 22px; border-radius: 50%; border: 3px solid var(--page); background: var(--ink); box-sizing: border-box; }
.slide::-webkit-slider-thumb { -webkit-appearance: none; margin-top: -8px; width: 22px; height: 22px; border-radius: 50%; border: 3px solid var(--page); background: var(--ink); box-sizing: border-box; }
.strip { display: grid; white-space: nowrap; grid-template-columns: repeat(${FULL}, minmax(0, 1fr)); margin: 4px 0 0; text-align: center; font-size: 15px; line-height: 32px; font-variant-numeric: tabular-nums; min-height: 32px; }
.strip span { background: var(--wash); } .strip span:first-child { border-radius: 8px 0 0 8px; } .strip span.last { border-radius: 0 8px 8px 0; }
.strip .top { font-weight: 600; box-shadow: inset 0 -3px var(--blue); }
.status { margin: 12px 0 0; min-height: 4.5em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
.key { font-size: 14px; color: var(--grey); margin: 12px 0 0; }
@media (max-width: 480px) { .bar .group button { padding: 0 11px; } .start { grid-template-columns: 1fr 1fr; gap: 8px; } .strip { font-size: 12.5px; letter-spacing: -.02em; } .status { min-height: 7.6em; } }
`;

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  root.innerHTML = `<div class="wrap">
    <div class="bar">
      <div class="group"><button type="button" class="main" data-do="slide"></button><button type="button" data-do="random">Random start</button><button type="button" data-do="reset">Reset</button></div>
      <fieldset class="size"><legend>Window</legend>${[FULL - 1, FULL].map(n =>
        `<label><input type="radio" name="size" value="${n}" aria-label="${n} numbers"><span>${n}</span></label>`).join("")}<i>numbers</i></fieldset>
    </div>
    <h3>Four starting numbers</h3>
    <div class="start">${NAMES.map((name, i) => `<div role="group" aria-label="${name} number"><button type="button" data-i="${i}" data-by="-1" aria-label="${name} number down">−</button><output></output><button type="button" data-i="${i}" data-by="1" aria-label="${name} number up">+</button></div>`).join("")}</div>
    <p class="rule"></p>
    <svg role="img" tabindex="-1"></svg>
    <input type="range" class="slide" min="0" step="1" aria-label="Position of the window">
    <div class="strip" aria-hidden="true"></div>
    <p class="status" role="status"></p>
    <p class="key"></p>
  </div>`;
  const $ = s => root.querySelector(s);
  const svg = $("svg"), slider = $(".slide"), outputs = [...root.querySelectorAll("output")], calm = matchMedia("(prefers-reduced-motion: reduce)");
  let start = [...FIRST], length = FULL, from = 0, x = sequence(start), timer = 0, width = 0;
  const last = () => SHOWN - length;

  function draw() {
    from = Math.min(from, last());
    const here = level(x, from, length), top = new Set();
    for (let j = from; j + 2 < from + length; j += 1) if (Math.min(x[j], x[j + 1], x[j + 2]) === here) [j, j + 1, j + 2].forEach(i => top.add(i));
    outputs.forEach((o, i) => { o.textContent = show(start[i]); });
    root.querySelectorAll("[data-by]").forEach(b => { b.disabled = Math.abs(start[b.dataset.i] + +b.dataset.by) > 10; });
    $(".rule").innerHTML = `Next number: the largest of ${start.slice(1).map(show).join(", ")} and 0, minus ${start[0] < 0 ? `(${show(start[0])})` : start[0]}, is <b>${show(x[4])}</b>. And so on.`;
    slider.max = last(); slider.value = from;
    slider.setAttribute("aria-valuetext", `Numbers ${from + 1} to ${from + length}, level ${here}`);
    $(".main").textContent = timer ? "Pause" : "Move window";
    plot(here, top);
    $(".strip").innerHTML = x.slice(from, from + length).map((v, i) => `<span class="${top.has(from + i) ? "top" : ""}${i === length - 1 ? " last" : ""}">${show(v)}</span>`).join("");
    if (!timer) report(here);
  }

  function plot(here, top) {
    width = Math.max(240, svg.clientWidth || 640);
    const high = 232, right = 58, step = (width - right) / SHOWN, wide = Math.min(16, step * .72);
    const max = Math.max(...x, 1), min = Math.min(...x, -1), unit = (high - 24) / (max - min), y = v => 12 + (max - v) * unit;
    const bar = (v, i) => {
      const h = Math.max(1.5, Math.abs(v) * unit), a = v < 0 ? y(0) : y(0) - h;
      return `<rect class="term${i >= from && i < from + length ? " in" : ""}${top.has(i) ? " top" : ""}" x="${(step * (i + .5) - wide / 2).toFixed(1)}" y="${a.toFixed(1)}" width="${wide.toFixed(1)}" height="${h.toFixed(1)}" rx="1.5"/>`;
    };
    svg.setAttribute("viewBox", `0 0 ${width} ${high}`);
    svg.setAttribute("aria-label", `The first ${SHOWN} numbers as bars. The dashed line marks the level ${here} of the window from number ${from + 1} to number ${from + length}.`);
    svg.innerHTML = `<rect class="frame" x="${(step * from).toFixed(1)}" y="1" width="${(step * length).toFixed(1)}" height="${high - 2}" rx="8"/>
      <path class="zero" d="M0 ${y(0).toFixed(1)}H${(width - right).toFixed(1)}"/>${x.map(bar).join("")}
      <path class="level" d="M0 ${y(here).toFixed(1)}H${(width - right).toFixed(1)}"/>
      <text x="${width}" y="${(y(here) + 5).toFixed(1)}" text-anchor="end">level ${show(here)}</text>`;
  }

  function report(here) {
    const all = Array.from({ length: last() + 1 }, (_, j) => level(x, j, length)), low = Math.min(...all), high = Math.max(...all);
    let at = from;
    while (Math.min(x[at], x[at + 1], x[at + 2]) !== here) at += 1;
    const best = `Best three neighbours in this window: ${x.slice(at, at + 3).map(show).join(", ")}. Their smallest number is ${show(here)}.`;
    let head, tail;
    if (length === FULL) { head = `Level ${show(here)}, in this window and in every other.`; tail = `${best} No choice of four starting numbers breaks the rule.`; }
    else if (low < high) { head = `Level ${show(here)} here, but it changes between ${show(low)} and ${show(high)}.`; tail = `${best} With ${length} numbers the rule fails: ${FULL} are needed.`; }
    else { head = `Level ${show(here)} in all windows shown.`; tail = `With ${length} numbers this can fail. Try the start ${WITNESS.join(", ")}, or some random ones.`; }
    $(".status").innerHTML = `<b>${head}</b><span>${tail}</span>`;
    const [v1, v2] = known(x.slice(from, from + 4));
    $(".key").textContent = `The level of three neighbours is their smallest number. The level of a window is the highest among its threes, marked in blue. Two other quantities that never change were known before; for this sequence they are ${show(v1)} and ${show(v2)}. Zixuan He announced a third one in December 2026; the note gives this formula and a proof.`;
  }

  const stop = () => { clearTimeout(timer); timer = 0; };
  function slide() {
    if (from >= last()) from = 0;
    if (calm.matches) { from = last(); draw(); return; }
    const step = () => {
      if (!element.isConnected) { timer = 0; return; }
      if (from >= last()) { timer = 0; draw(); return; }
      from += 1; timer = setTimeout(step, 140); draw();
    };
    timer = setTimeout(step, 140); draw();
  }
  const set = next => { start = next; x = sequence(start); draw(); };
  const actions = {
    random() { set(start.map(() => Math.floor(Math.random() * 19) - 9)); },
    reset() { from = 0; set([...FIRST]); },
  };
  root.addEventListener("click", e => {
    const b = e.target.closest("button");
    if (!b) return;
    const going = timer > 0;
    stop();
    if (b.dataset.do === "slide") { if (going) draw(); else slide(); }
    else if (b.dataset.do) actions[b.dataset.do]();
    else set(start.map((v, i) => (i === +b.dataset.i ? v + +b.dataset.by : v)));
  });
  root.addEventListener("input", e => {
    stop();
    if (e.target === slider) from = +slider.value; else length = +e.target.value;
    draw();
  });
  // Drag the window on the picture itself.
  const grab = e => { from = Math.min(last(), Math.max(0, Math.round((e.clientX - svg.getBoundingClientRect().left) / ((width - 58) / SHOWN) - length / 2))); draw(); };
  let held = false;
  svg.addEventListener("pointerdown", e => { if (e.button) return; stop(); held = true; svg.setPointerCapture(e.pointerId); grab(e); });
  svg.addEventListener("pointermove", e => { if (held) grab(e); });
  for (const type of ["pointerup", "pointercancel"]) svg.addEventListener(type, () => { held = false; });

  $(`input[value="${length}"]`).checked = true;
  draw();
  new ResizeObserver(() => { if (Math.abs(svg.clientWidth - width) > 1) draw(); }).observe(svg);
}
