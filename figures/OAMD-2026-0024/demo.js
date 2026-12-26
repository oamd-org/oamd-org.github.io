// Zero forcing on powers of a grid: an interactive companion to OAMD-2026-0024.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.

const ROWS = 6, COLS = 10, CELLS = ROWS * COLS;
const row = i => Math.floor(i / COLS), col = i => i % COLS;
const dist = (i, j) => Math.abs(row(i) - row(j)) + Math.abs(col(i) - col(j));
const fewest = k => k * Math.min(ROWS, COLS);            // Theorem 1, valid for 1 <= k < max(ROWS, COLS)
const all = [...Array(CELLS).keys()];
const optimal = k => new Set(all.filter(i => col(i) < k));
const plural = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;

/** The open squares that square i sees, that is, those within k steps of it. */
const openSeen = (i, filled, k) => all.filter(j => j !== i && dist(i, j) <= k && !filled.has(j));

/** All moves from a start, in waves: a filled square whose view holds one open square fills it. */
export function solve(start, k) {
  const filled = new Set(start), moves = [];
  for (let wave = true; wave;) {
    wave = false;
    const targets = new Map();
    for (const u of filled) {
      const open = openSeen(u, filled, k);
      if (open.length === 1 && !targets.has(open[0])) targets.set(open[0], u);
    }
    for (const [w, u] of [...targets].sort((a, b) => a[0] - b[0])) {
      filled.add(w); moves.push([u, w]); wave = true;
    }
  }
  return moves;
}

const CSS = `
:host { display: block; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8; --hot:#d2703a;
  --accent:#24468f; --on:#fff; --r0:29,58,120; --r1:174,190,220; color: var(--ink);
  font: 400 16px/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) { :host { --page:#111317; --ink:#eceef0; --grey:#a3abb5; --open:#20262d;
  --line:#3a434d; --hot:#d9783f; --accent:#9db8f0; --on:#111317; --r0:169,196,245; --r1:51,71,110; } }
* { box-sizing: border-box; }
.wrap { max-width: 720px; margin: 0 auto; }
.bar { display: flex; flex-wrap: wrap; gap: 10px 20px; align-items: center; justify-content: space-between; margin: 0 0 12px; }
.group { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
.bar button { font: inherit; font-weight: 500; font-size: 15px; min-height: 40px; padding: 0 14px; border-radius: 8px;
  border: 1px solid var(--line); background: transparent; color: var(--ink); cursor: pointer; }
.bar button:hover { border-color: var(--grey); }
.bar button.main { background: var(--accent); border-color: var(--accent); color: var(--on); min-width: 84px; }
.bar button:disabled { opacity: .45; cursor: default; }
.reach { border: 0; margin: 0; padding: 0; display: flex; align-items: center; gap: 8px; }
.reach legend, .reach i { float: left; padding: 0; color: var(--grey); font-size: 15px; font-style: normal; }
.reach label { position: relative; }
.reach input { position: absolute; opacity: 0; inset: 0; width: 100%; height: 100%; margin: 0; cursor: pointer; }
.reach span { display: grid; place-items: center; width: 36px; height: 36px; border-radius: 8px; border: 1px solid var(--line); font-weight: 500; font-size: 15px; }
.reach input:checked + span { border: 2px solid var(--accent); }
.board { position: relative; display: grid; grid-template-columns: repeat(${COLS}, 1fr); touch-action: manipulation; }
.cell { appearance: none; border: 0; background: none; padding: 0; margin: 0; aspect-ratio: 1; position: relative; cursor: pointer; outline: none; }
.cell::before { content: ""; position: absolute; inset: 6%; border-radius: 16%; background: var(--fill, var(--open)); transition: background-color .18s; }
.cell:hover::before { box-shadow: inset 0 0 0 2px var(--grey); }
.cell.start::before { background: var(--ink); }
.cell.now::before { background: var(--hot); }
.cell:focus-visible::after { content: ""; position: absolute; inset: 0; border-radius: 20%; border: 3px solid var(--accent); }
.bar button:focus-visible, .reach input:focus-visible + span { outline: 3px solid var(--accent); outline-offset: 2px; }
svg { position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; overflow: visible; }
svg path { fill: none; vector-effect: non-scaling-stroke; stroke-linejoin: round; stroke-linecap: round; }
.halo { stroke: var(--page); stroke-width: 7px; } .edge { stroke: var(--hot); stroke-width: 3px; }
.peek .halo { stroke-width: 5px; } .peek .edge { stroke: var(--grey); stroke-width: 2px; }
.dot { fill: var(--hot); stroke: var(--page); stroke-width: .05; }
.status { margin: 12px 0 0; min-height: 4.5em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
@media (prefers-reduced-motion: reduce) { .cell::before { transition: none; } }
`;

/** Outline of the squares within k steps of square i, in units of one square. */
function viewOutline(i, k) {
  const inside = (r, c) => r >= 0 && r < ROWS && c >= 0 && c < COLS && Math.abs(r - row(i)) + Math.abs(c - col(i)) <= k;
  const next = new Map(), key = (x, y) => `${x} ${y}`;
  for (const j of all) {
    const r = row(j), c = col(j);
    if (!inside(r, c)) continue;
    if (!inside(r - 1, c)) next.set(key(c, r), key(c + 1, r));
    if (!inside(r, c + 1)) next.set(key(c + 1, r), key(c + 1, r + 1));
    if (!inside(r + 1, c)) next.set(key(c + 1, r + 1), key(c, r + 1));
    if (!inside(r, c - 1)) next.set(key(c, r + 1), key(c, r));
  }
  const first = next.keys().next().value, path = [first];
  for (let p = next.get(first); p !== first; p = next.get(p)) path.push(p);
  return `M${path.join("L")}Z`;
}

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  root.innerHTML = `<div class="wrap">
    <div class="bar">
      <div class="group"><button type="button" class="main" data-do="play">Play</button><button type="button" data-do="step">One move</button></div>
      <fieldset class="reach"><legend>Each square sees</legend>${[1, 2, 3, 4].map(k =>
        `<label><input type="radio" name="reach" value="${k}" aria-label="${plural(k, "step")}"><span>${k}</span></label>`).join("")}<i>steps</i></fieldset>
    </div>
    <div class="board" role="group" aria-label="Grid of ${ROWS} rows and ${COLS} columns. Arrow keys move, space chooses a starting square."></div>
    <p class="status" role="status"></p>
    <div class="bar"><div class="group"><button type="button" data-do="best">Show an optimal start</button><button type="button" data-do="clear">Clear</button></div></div>
  </div>`;
  const $ = s => root.querySelector(s);
  const board = $(".board"), status = $(".status"), playButton = $('[data-do="play"]'), stepButton = $('[data-do="step"]');
  const calm = matchMedia("(prefers-reduced-motion: reduce)");

  const cells = all.map(i => {
    const b = document.createElement("button");
    b.type = "button"; b.className = "cell"; b.tabIndex = i ? -1 : 0; b.dataset.i = i;
    board.append(b);
    return b;
  });
  board.insertAdjacentHTML("beforeend", `<svg viewBox="0 0 ${COLS} ${ROWS}" aria-hidden="true"><g class="view"><path class="halo"/><path class="edge"/></g><g class="go"><path class="halo"/><path class="edge"/><circle class="dot" r=".16"/></g></svg>`);
  const view = $(".view"), go = $(".go");

  let k = 2, start = optimal(k), moves = [], done = 0, timer = 0, played = false;
  start.delete(5 * COLS + 1);                          // one square short of an optimal start: play gets stuck

  const reset = () => { clearTimeout(timer); timer = 0; done = 0; played = false; moves = solve(start, k); draw(); };
  const filledNow = () => new Set([...start, ...moves.slice(0, done).map(m => m[1])]);

  function outline(i, peek) {
    view.setAttribute("visibility", i === null ? "hidden" : "visible");
    view.setAttribute("class", peek ? "view peek" : "view");
    if (i !== null) for (const p of view.children) p.setAttribute("d", viewOutline(i, k));
  }

  function draw() {
    const order = new Map(moves.slice(0, done).map((m, n) => [m[1], n]));
    const last = done ? moves[done - 1] : null, finished = done === moves.length;
    const show = last && !(finished && played && !timer);
    const span = Math.max(1, moves.length - 1);
    cells.forEach((b, i) => {
      const n = order.get(i), s = start.has(i);
      b.className = `cell${s ? " start" : ""}${show && last[1] === i ? " now" : ""}`;
      if (n === undefined) b.style.removeProperty("--fill");
      else {
        const t = (n / span).toFixed(3);
        b.style.setProperty("--fill", `color-mix(in srgb, rgb(var(--r1)) ${(t * 100).toFixed(1)}%, rgb(var(--r0)))`);
      }
      b.setAttribute("aria-pressed", s);
      b.setAttribute("aria-label", `Row ${row(i) + 1}, column ${col(i) + 1}, ${s ? "start" : n === undefined ? "open" : "filled"}`);
    });
    outline(show ? last[0] : null, false);
    go.setAttribute("visibility", show ? "visible" : "hidden");
    if (show) {
      const [u, w] = last, d = `M${col(u) + .5} ${row(u) + .5}L${col(w) + .5} ${row(w) + .5}`;
      go.children[0].setAttribute("d", d); go.children[1].setAttribute("d", d);
      go.children[2].setAttribute("cx", col(u) + .5); go.children[2].setAttribute("cy", row(u) + .5);
    }
    playButton.textContent = timer ? "Pause" : finished && done ? "Replay" : "Play";
    playButton.disabled = !start.size;
    stepButton.disabled = finished || !!timer;
    report();
  }

  function report() {
    if (timer) return;                                 // speak only when the board is at rest
    const z = fewest(k), s = start.size, total = s + done;
    let head, tail = "";
    if (!s) { head = "Choose starting squares, then press play."; tail = `A filled square fills another when that is the only open square within ${plural(k, "step")}.`; }
    else if (!done && !played && total < CELLS) {
      head = `Start: ${plural(s, "square")}.`;
      tail = `${moves.length ? "" : "No move is possible yet. "}The fewest that can fill this grid: ${z}.`;
    }
    else if (done < moves.length) { head = `${total} of ${CELLS} filled.`; tail = "The outlined square had only one open square in view, so it filled it."; }
    else if (total === CELLS) {
      head = `All ${CELLS} filled from ${plural(s, "square")}.`;
      tail = s === z ? "No smaller start can do this." : `The fewest that can: ${z}.`;
    } else {
      head = `Stuck at ${total} of ${CELLS}.`;
      tail = s < z ? `You started with ${s}. Fewer than ${z} squares never fill this grid.`
        : `${plural(s, "square")} can be enough, but not in these places.`;
    }
    status.innerHTML = `<b>${head}</b><span>${tail}</span>`;
  }

  function tick() {
    if (!element.isConnected) { timer = 0; return; }
    if (done >= moves.length) { timer = 0; draw(); return; }
    done += 1;
    timer = setTimeout(tick, Math.max(70, Math.min(260, 5200 / moves.length)));
    draw();
  }

  const actions = {
    play() {
      if (timer) { clearTimeout(timer); timer = 0; draw(); return; }
      if (done === moves.length) done = 0;
      played = true;
      if (calm.matches || !moves.length) { done = moves.length; draw(); return; }
      status.innerHTML = "<b>Playing.</b><span>Orange: a filled square and the only open square in its view.</span>";
      timer = 1; tick();
    },
    step() { if (done < moves.length) { done += 1; played = false; draw(); } },
    best() { start = optimal(k); reset(); },
    clear() { start = new Set(); reset(); },
  };
  root.addEventListener("click", e => {
    const act = e.target.closest("[data-do]"), cell = e.target.closest(".cell");
    if (act) actions[act.dataset.do]();
    else if (cell) {
      const i = +cell.dataset.i;
      if (!start.delete(i)) start.add(i);
      reset();
    }
  });
  root.addEventListener("change", e => { if (e.target.name === "reach") { k = +e.target.value; reset(); } });

  // Arrow keys move between squares. Hovering or focusing a square shows what it sees.
  const focusOn = i => { cells.forEach((b, j) => { b.tabIndex = i === j ? 0 : -1; }); cells[i].focus(); };
  board.addEventListener("keydown", e => {
    const i = cells.indexOf(e.target), r = row(i), c = col(i);
    const to = { ArrowLeft: c > 0 && i - 1, ArrowRight: c < COLS - 1 && i + 1, ArrowUp: r > 0 && i - COLS,
      ArrowDown: r < ROWS - 1 && i + COLS, Home: r * COLS, End: r * COLS + COLS - 1 }[e.key];
    if (to === undefined) return;
    e.preventDefault();
    if (to !== false) focusOn(to);
  });
  const peek = e => { const c = e.target.closest?.(".cell"); if (c && !timer && !done) outline(+c.dataset.i, true); };
  const unpeek = () => { if (!timer && !done) outline(null); };
  board.addEventListener("pointerover", e => { if (e.pointerType === "mouse") peek(e); });
  board.addEventListener("pointerleave", unpeek);
  board.addEventListener("focusin", e => { if (e.target.matches(":focus-visible")) peek(e); });
  board.addEventListener("focusout", unpeek);

  $(`input[value="${k}"]`).checked = true;
  reset();
}
