// One random resident decides: an interactive companion to OAMD-2026-0055.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.

const LIMIT = 1.5;                                       // Theorem: the ratio of the proportional rule is exactly 3/2
const NAMES = ["library", "sports hall"], L = 1, S = 2;  // what a resident wants: L, S or L + S
const show = x => String(Number(x.toPrecision(4)));

/** Best choice and random draw for residents {at, wants}: at is a home in [0, 1], wants is 1, 2 or 3. */
export function evaluate(people) {
  const total = (j, y) => people.reduce((sum, p) => sum + (p.wants & (j + 1) ? 1 - Math.abs(p.at - y) : 0), 0);
  const fans = [0, 1].map(j => people.filter(p => p.wants & (j + 1)).length);
  const chance = fans.map(n => n / (fans[0] + fans[1])); // used when the drawn resident wants both
  const draws = people.map(p => {
    const parts = [0, 1].map(j => (p.wants === j + 1 ? 1 : p.wants === 3 ? chance[j] : 0));
    return parts.map((part, j) => part && part * total(j, p.at));
  });
  let best = { value: -1 };                              // some home is always a best place
  for (const p of people) for (const j of [0, 1]) {
    const value = total(j, p.at);
    if (value > best.value + 1e-9) best = { value, j, at: p.at };
  }
  const mean = draws.reduce((sum, d) => sum + d[0] + d[1], 0) / people.length;
  return { draws, chance, best, mean, ratio: best.value / mean };
}

const street = (...list) => list.map(([tenths, wants]) => ({ at: tenths / 10, wants }));
export const FIRST = street([0, L], [2, L], [3, L + S], [6, S], [8, S], [10, L]);
export const WORST = street([0, L], [0, L], [0, L], [0, S], [10, L], [10, S]);  // Step 4 of the proof

const CSS = `
:host { display: block; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8;
  --accent:#24468f; --on:#fff; --blue:#2f57a6; --orange:#d2703a; color: var(--ink);
  font: 400 16px/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) { :host { --page:#111317; --ink:#eceef0; --grey:#a3abb5; --open:#20262d;
  --line:#3a434d; --accent:#9db8f0; --on:#111317; --blue:#5f8ce0; --orange:#d9783f; } }
* { box-sizing: border-box; }
.wrap { max-width: 720px; margin: 0 auto; --token: 48px; --tail: 44px; }
.bar { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin: 0 0 16px; }
.bar button { font: inherit; font-weight: 500; font-size: 15px; min-height: 40px; padding: 0 14px; border-radius: 8px;
  border: 1px solid var(--line); background: transparent; color: var(--ink); cursor: pointer; }
.bar button:hover { border-color: var(--grey); }
.bar button.main { background: var(--accent); border-color: var(--accent); color: var(--on); }
.bar button:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.two { display: grid; grid-template-columns: minmax(0, 1fr) minmax(0, 1fr); column-gap: 20px; }
.head { font-size: 15px; font-weight: 600; line-height: 1.35; align-items: end; }
.note { font-size: 14px; color: var(--grey); line-height: 24px; height: 24px; }
.note div { position: relative; }
.note span { position: absolute; white-space: nowrap; }
.note b { font-weight: 600; color: var(--ink); }
.board { position: relative; }
.row { height: 46px; align-items: center; }
.home { position: relative; height: 46px; }
.home::before { content: ""; position: absolute; left: calc(var(--token) / 2); right: calc(var(--token) / 2); top: 50%; height: 1px; background: var(--line); }
.person { appearance: none; font: inherit; border: 0; background: none; padding: 0; margin: 0; position: absolute; top: 0;
  left: calc(var(--x) * (100% - var(--token))); width: var(--token); height: 46px; display: grid; place-items: center;
  cursor: grab; outline: none; touch-action: pan-y; user-select: none; -webkit-user-select: none; transition: left .18s; }
.person.held { cursor: grabbing; transition: none; z-index: 2; }
.pill { display: grid; grid-template-columns: 22px 22px; gap: 2px; padding: 2px; border-radius: 9px; background: var(--page); box-shadow: 0 0 0 1.5px var(--grey); }
.pill i, .key i { font-style: normal; font-weight: 600; font-size: 14px; line-height: 24px; height: 24px; text-align: center; color: var(--grey); }
.pill i { border-radius: 7px 2px 2px 7px; } .pill i + i { border-radius: 2px 7px 7px 2px; }
.person:hover .pill { box-shadow: 0 0 0 2px var(--ink); }
.person:focus-visible .pill { box-shadow: 0 0 0 2px var(--page), 0 0 0 5px var(--accent); }
.pill .l, .key .l { background: var(--blue); color: var(--page); } .pill .s, .key .s { background: var(--orange); color: #0a0d11; }
.sum { display: flex; align-items: center; height: 46px; }
.sum i { height: 20px; flex: none; width: calc(var(--w) * (100% - var(--tail))); transition: width .18s; }
.sum .l { background: var(--blue); } .sum .s { background: var(--orange); }
.sum .l + .s.on { border-left: 2px solid var(--page); } .sum .end { border-radius: 0 4px 4px 0; }
.sum b { font-weight: 500; font-size: 15px; padding: 0 4px; margin-left: 3px; background: var(--page); position: relative; z-index: 1; line-height: 22px; border-radius: 4px; }
.marks { position: absolute; inset: 0; pointer-events: none; }
.marks div { position: relative; }
.marks u { position: absolute; top: 0; bottom: 0; width: 0; border-left: 1.5px dashed var(--grey); transition: left .18s; }
.marks .solid { border-left: 2px solid var(--ink); }
.key { display: flex; flex-wrap: wrap; gap: 4px 16px; margin: 8px 0 0; font-size: 14px; color: var(--grey); }
.key span { display: inline-flex; align-items: center; gap: 6px; } .key i { width: 22px; border-radius: 5px; }
.meter { position: relative; height: 8px; margin: 20px 0 0; border-radius: 4px; background: var(--open); }
.meter i { position: absolute; inset: 0 auto 0 0; width: calc(var(--w) * 100%); min-width: 8px; border-radius: 4px; background: var(--accent); transition: width .18s; }
.scale { display: flex; justify-content: space-between; font-size: 14px; color: var(--grey); margin-top: 4px; }
.status { margin: 10px 0 0; min-height: 6em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
@media (max-width: 480px) { .status { min-height: 8.2em; } .two { column-gap: 12px; } }
@media (prefers-reduced-motion: reduce) { * { transition: none !important; } }
`;

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  root.innerHTML = `<div class="wrap">
    <div class="bar"><button type="button" class="main" data-do="worst">Show the worst case</button><button type="button" data-do="random">Random street</button></div>
    <div class="two head"><div>Six homes on one street</div><div>Total benefit if this person is drawn</div></div>
    <div class="two note" aria-hidden="true"><div><span class="place"></span></div><div><span class="top"></span></div></div>
    <div class="board" role="group" aria-label="Six residents. Left and right arrow keys move a home, space changes what the person wants.">
      <div class="marks two" aria-hidden="true"><div><u class="solid" data-mark="place"></u></div><div><u class="solid" data-mark="best"></u><u data-mark="mean"></u></div></div>
      ${FIRST.map((_, i) => `<div class="row two"><div class="home"><button type="button" class="person" data-i="${i}"><span class="pill"><i>L</i><i>S</i></span></button></div><div class="sum" aria-hidden="true"><i class="l"></i><i class="s"></i><b></b></div></div>`).join("")}
    </div>
    <div class="two note" aria-hidden="true"><div></div><div><span class="bottom"></span></div></div>
    <p class="key"><span><i class="l">L</i>wants the library</span><span><i class="s">S</i>wants the sports hall</span><span>Tap a person to change this, drag to move the home. The street has length 1. Benefit: 1 minus the distance, or 0 if the building is not wanted.</span></p>
    <div class="meter" aria-hidden="true"><i></i></div>
    <div class="scale" aria-hidden="true"><span>1: nothing lost</span><span>limit 1.5</span></div>
    <p class="status" role="status"></p>
  </div>`;
  const $ = s => root.querySelector(s), $$ = s => [...root.querySelectorAll(s)];
  const persons = $$(".person"), sums = $$(".sum"), board = $(".board");
  const mark = Object.fromEntries($$("[data-mark]").map(u => [u.dataset.mark, u]));
  let people = structuredClone(FIRST);

  const onStreet = at => `calc(var(--token) / 2 + ${at} * (100% - var(--token)))`;
  const onScale = v => `calc(${v / people.length} * (100% - var(--tail)))`;
  const where = at => (at === 0 ? "at the left end" : at === 1 ? "at the right end" : `${show(at)} from the left end`);
  // A label is centred on its mark, but stays inside its column.
  const label = (node, html, left) => {
    node.innerHTML = html;
    const w = Math.ceil(node.offsetWidth);
    node.style.left = `clamp(0px, ${left} - ${w / 2}px, 100% - ${w}px)`;
  };

  function draw() {
    const now = evaluate(people), n = people.length;
    persons.forEach((b, i) => {
      const { at, wants } = people[i], [l, s] = now.draws[i];
      b.style.setProperty("--x", at);
      const [pl, ps] = b.querySelectorAll("i");
      pl.className = wants & L ? "l" : ""; ps.className = wants & S ? "s" : "";
      const [bl, bs, value] = sums[i].children;
      bl.style.setProperty("--w", l / n); bs.style.setProperty("--w", s / n);
      bl.className = `l${s ? "" : " end"}`; bs.className = `s${s ? " end" : ""}${s && l ? " on" : ""}`;
      value.textContent = show(l + s);
      const wish = wants === 3 ? "both buildings" : `the ${NAMES[wants - 1]}`;
      b.setAttribute("aria-label", `Person ${i + 1}, home ${where(at)}, wants ${wish}. If drawn, the total benefit is ${show(l + s)}${wants === 3 ? " on average" : ""}.`);
    });
    const { best, mean, ratio } = now, name = NAMES[best.j];
    mark.place.style.left = onStreet(best.at);
    mark.best.style.left = onScale(best.value); mark.mean.style.left = onScale(mean);
    label($(".place"), `best: <b>${name}</b> here`, onStreet(best.at));
    label($(".top"), `best choice <b>${show(best.value)}</b>`, onScale(best.value));
    label($(".bottom"), `random draw <b>${show(mean)}</b>`, onScale(mean));
    $(".meter i").style.setProperty("--w", Math.min(1, (ratio - 1) / (LIMIT - 1)));
    const worst = ratio > LIMIT - 1e-9;
    $(".status").innerHTML = `<b>${ratio < 1 + 1e-9 ? "Nothing is lost: every draw is a best choice."
      : `The best choice is ${show(ratio)} times as good as the random draw.`}</b><span>Best: the ${name} ${where(best.at)}, total ${show(best.value)}. Random draw: ${show(mean)} on average. ${
      worst ? "No street, with any number of people, goes above 1.5." : "Try to raise the number. It never goes above 1.5."}</span>`;
  }

  const change = i => { people[i].wants = people[i].wants % 3 + 1; draw(); };
  const move = (i, at) => {
    const to = Math.min(10, Math.max(0, Math.round(at * 10))) / 10;
    if (to !== people[i].at) { people[i].at = to; draw(); }
  };
  const actions = {
    worst() { people = structuredClone(WORST); draw(); },
    random() {
      people = people.map(() => ({ at: Math.floor(Math.random() * 11) / 10, wants: 1 + Math.floor(Math.random() * 3) }))
        .sort((a, b) => a.at - b.at);
      draw();
    },
  };
  let held = null;                                       // the person under the finger, and whether it moved
  root.addEventListener("click", e => {
    const act = e.target.closest("[data-do]"), person = e.target.closest(".person");
    if (act) actions[act.dataset.do]();
    else if (person && !(held?.moved && held.i === +person.dataset.i)) change(+person.dataset.i);
    held = null;
  });
  board.addEventListener("pointerdown", e => {
    const person = e.target.closest(".person");
    if (!person || e.button) { held = null; return; }
    held = { i: +person.dataset.i, person, from: e.clientX, at: people[+person.dataset.i].at, moved: false, down: true };
    person.setPointerCapture(e.pointerId);
  });
  board.addEventListener("pointermove", e => {
    if (!held?.down) return;
    const dx = e.clientX - held.from;
    if (!held.moved && Math.abs(dx) < 6) return;
    held.moved = true;
    held.person.classList.add("held");
    move(held.i, held.at + dx / (held.person.parentElement.clientWidth - held.person.offsetWidth));
  });
  const release = () => { if (held) { held.down = false; held.person.classList.remove("held"); } };
  board.addEventListener("pointerup", release);
  board.addEventListener("pointercancel", () => { release(); held = null; });
  board.addEventListener("keydown", e => {
    const person = e.target.closest(".person"), by = { ArrowLeft: -.1, ArrowRight: .1 }[e.key];
    if (!person) return;
    held = null;
    const i = +person.dataset.i;
    if (by) move(i, people[i].at + by);
    else if (e.key === "ArrowUp" || e.key === "ArrowDown") persons[Math.min(5, Math.max(0, i + (e.key === "ArrowUp" ? -1 : 1)))].focus();
    else return;
    e.preventDefault();
  });
  draw();
}
