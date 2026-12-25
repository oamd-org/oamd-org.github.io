// Transversals of Latin squares: an interactive companion to OAMD-2026-0059.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.

const SIZES = [4, 5, 6, 7, 8], TYPES = ["A", "B", "C", "D"];
// The example of order eight in the study, Section 3. The board shows the numbers 1 to 8 for 0 to 7.
export const FIRST = ["01234567", "17520643", "26453701", "30746125", "43671250", "52107436", "64315072", "75062314"]
  .map(row => [...row].map(Number));
const plural = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;

/** Is a permutation, given as a list, even? A cycle of k entries takes k - 1 swaps. */
function isEven(p) {
  let seen = 0, swaps = 0;
  for (let i = 0; i < p.length; i += 1) for (let k = i; !(seen >> k & 1); k = p[k]) { seen |= 1 << k; if (p[k] !== i) swaps += 1; }
  return swaps % 2 === 0;
}

/** Type of a transversal, given as the column used in each row: 0 all three shuffles even, 1, 2, 3 only that one even. */
export function typeOf(square, cols) {
  const symbolOfColumn = [], rowOfSymbol = [];
  cols.forEach((c, r) => { symbolOfColumn[c] = square[r][c]; rowOfSymbol[square[r][c]] = r; });
  const even = [cols, symbolOfColumn, rowOfSymbol].map(isEven);
  return even.every(Boolean) ? 0 : 1 + even.indexOf(true);       // never exactly one odd: together they give the identity
}

/** All transversals, each as the list of columns used in rows 0, 1, 2, ... */
export function transversals(square) {
  const n = square.length, found = [], cols = [];
  const go = (r, usedCols, usedSymbols) => {
    if (r === n) { found.push([...cols]); return; }
    for (let c = 0; c < n; c += 1) {
      const s = square[r][c];
      if (usedCols >> c & 1 || usedSymbols >> s & 1) continue;
      cols[r] = c;
      go(r + 1, usedCols | 1 << c, usedSymbols | 1 << s);
    }
  };
  go(0, 0, 0);
  return found;
}

/** A random Latin square, filled row by row. Every partial filling by full rows can be completed. */
export function randomSquare(n, random = Math.random) {
  const square = [], taken = Array(n).fill(0);
  while (square.length < n) {
    const row = [];
    const go = (c, used) => {
      if (c === n) return true;
      const free = [...Array(n).keys()].filter(s => !((taken[c] | used) >> s & 1));
      for (let i = free.length - 1; i > 0; i -= 1) { const j = Math.floor(random() * (i + 1)); [free[i], free[j]] = [free[j], free[i]]; }
      return free.some(s => { row[c] = s; return go(c + 1, used | 1 << s); });
    };
    go(0, 0);
    row.forEach((s, c) => { taken[c] |= 1 << s; });
    square.push(row);
  }
  return square;
}

export function countTypes(square, list = transversals(square)) {
  const totals = [0, 0, 0, 0];
  for (const cols of list) totals[typeOf(square, cols)] += 1;
  return totals;
}
/** "odd", "even" or "mixed" */
const verdict = totals => (totals.every(t => t % 2) ? "odd" : totals.some(t => t % 2) ? "mixed" : "even");

const CSS = `
:host { display: block; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8;
  --accent:#1f5fd0; --on:#fff; --blue:#257de0; --orange:#f47230; color: var(--ink);
  font: 400 16px/1.5 Inter, system-ui, sans-serif; }
@media (prefers-color-scheme: dark) { :host { --page:#101317; --ink:#eceef0; --grey:#a3abb5; --open:#20262d;
  --line:#3a434d; --accent:#7db0ff; --on:#101317; --blue:#338ced; --orange:#e76624; } }
* { box-sizing: border-box; }
.wrap { max-width: 720px; margin: 0 auto; }
.bar { display: flex; flex-wrap: wrap; gap: 10px 20px; align-items: center; justify-content: space-between; margin: 0 0 16px; }
.group { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
.group button { font: inherit; font-weight: 500; font-size: 15px; min-height: 40px; padding: 0 14px; border-radius: 8px;
  border: 1px solid var(--line); background: transparent; color: var(--ink); cursor: pointer; }
.group button:hover { border-color: var(--grey); }
.group button.main { background: var(--accent); border-color: var(--accent); color: var(--on); }
.group button:disabled { opacity: .45; cursor: default; }
.size { border: 0; margin: 0; padding: 0; display: flex; align-items: center; gap: 8px; }
.size legend { float: left; padding: 0; color: var(--grey); font-size: 15px; }
.size label { position: relative; }
.size input { position: absolute; opacity: 0; inset: 0; width: 100%; height: 100%; margin: 0; cursor: pointer; }
.size span { display: grid; place-items: center; width: 36px; height: 36px; border-radius: 8px; border: 1px solid var(--line); font-weight: 500; font-size: 15px; }
.size input:checked + span { border: 2px solid var(--accent); }
.group button:focus-visible, .size input:focus-visible + span { outline: 3px solid var(--accent); outline-offset: 2px; }
.play { display: grid; grid-template-columns: minmax(0, 420px) minmax(0, 1fr); gap: 20px 28px; align-items: start; }
.board { display: grid; grid-template-columns: repeat(var(--n), 1fr); aspect-ratio: 1; touch-action: manipulation; }
.cell { appearance: none; border: 0; background: none; padding: 0; margin: 0; position: relative; cursor: pointer; outline: none; z-index: 0;
  font: inherit; font-size: 18px; font-weight: 500; color: var(--ink); font-variant-numeric: tabular-nums; }
.cell::before { content: ""; position: absolute; inset: 5%; border-radius: 16%; background: var(--open); transition: background-color .18s; z-index: -1; }
.cell.used { color: var(--grey); font-weight: 400; } .cell.used::before { background: transparent; }
.cell.on { color: var(--on); font-weight: 600; } .cell.on::before { background: var(--accent); }
.cell:hover::before { box-shadow: inset 0 0 0 2px var(--grey); }
.cell:focus-visible::after { content: ""; position: absolute; inset: 0; border-radius: 20%; border: 3px solid var(--accent); }
.cell.on:focus-visible::after { inset: -3px; }
.side h3 { font-size: 15px; font-weight: 600; margin: 0 0 8px; line-height: 1.4; }
.types { list-style: none; margin: 0; padding: 0; display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
.types li { border: 1px solid var(--line); border-radius: 8px; padding: 8px 12px; min-width: 0; }
.types li.here { border-color: var(--accent); box-shadow: inset 0 0 0 1px var(--accent); }
.name { display: flex; justify-content: space-between; align-items: center; gap: 4px; font-size: 14px; color: var(--grey); }
.marks { display: inline-flex; gap: 3px; } .marks i { width: 9px; height: 9px; border-radius: 50%; border: 1.5px solid var(--grey); }
.marks i.odd { background: var(--grey); }
.types b { display: block; font-size: 26px; line-height: 1.3; font-weight: 600; }
.types em { display: flex; align-items: center; gap: 6px; font-style: normal; font-size: 14px; line-height: 1.4; }
.types em::before { content: ""; width: 10px; height: 10px; border-radius: 3px; border: 1.5px solid var(--grey); } .types em.odd::before { background: var(--blue); border-color: var(--blue); }
.tally { margin: 12px 0 0; font-size: 15px; color: var(--grey); min-height: 3em; } .tally b { color: var(--ink); font-weight: 600; }
.status { margin: 12px 0; min-height: 8.6em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
.key { font-size: 14px; color: var(--grey); margin: 20px 0 0; } .key .marks { gap: 0; vertical-align: -1px; }
@media (max-width: 600px) { .play { grid-template-columns: minmax(0, 1fr); } .types { grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 6px; }
  .types li { padding: 6px 8px; } .types b { font-size: 21px; } .name { flex-direction: column; align-items: flex-start; } .side { display: flex; flex-direction: column; }
  .side .status, .side .group { order: -1; } .side .status { margin: 0 0 12px; min-height: 7.2em; } .side h3 { margin-top: 20px; } .tally { min-height: 0; } }
@media (prefers-reduced-motion: reduce) { .cell::before { transition: none; } }
`;

const MARKS = [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]];      // which of the three shuffles are odd

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  root.innerHTML = `<div class="wrap">
    <div class="bar">
      <div class="group"><button type="button" class="main" data-do="fresh">New square</button><button type="button" data-do="many">Try 100 squares</button></div>
      <fieldset class="size"><legend>Size</legend>${SIZES.map(n =>
        `<label><input type="radio" name="size" value="${n}" aria-label="${n} by ${n}"><span>${n}</span></label>`).join("")}</fieldset>
    </div>
    <div class="play">
      <div class="board" role="group"></div>
      <div class="side"><h3>Its transversals, by type</h3>
        <ul class="types">${TYPES.map((name, j) => `<li><span class="name">Type ${name}<span class="marks" aria-hidden="true">${
          MARKS[j].map(odd => `<i${odd ? ' class="odd"' : ""}></i>`).join("")}</span></span><b></b><em></em></li>`).join("")}</ul>
        <p class="tally"></p>
        <p class="status" role="status"></p>
        <div class="group"><button type="button" data-do="show">Show a transversal</button><button type="button" data-do="clear">Clear</button></div></div>
    </div>
    <p class="key">Read a transversal as three shuffles: rows to columns, columns to numbers, numbers to rows. Each takes an even (<span class="marks"><i></i></span>) or an odd (<span class="marks"><i class="odd"></i></span>) number of swaps. Type A: all three are even. Types B, C, D: only the first, second or third is even. No other case is possible. D. Best and I. M. Wanless proved the rule for the sizes 2, 6, 10, … in 2020 and conjectured it for all even sizes. The GitHub user burgerge first proved that; the note gives another proof.</p>
  </div>`;
  const $ = s => root.querySelector(s);
  const board = $(".board"), status = $(".status"), cards = [...root.querySelectorAll(".types li")];
  let n = 8, square, list, totals, cells = [], picks = new Map();  // picks: row -> column
  let swapped = false;
  const tallies = Object.fromEntries(SIZES.map(s => [s, { odd: 0, even: 0, mixed: 0 }]));

  function load(next) {
    square = next; list = transversals(square); totals = countTypes(square, list);
    tallies[n][verdict(totals)] += 1;
    picks = new Map(); swapped = false;
  }

  function build() {
    board.style.setProperty("--n", n);
    board.setAttribute("aria-label", `Grid of ${n} rows and ${n} columns. Arrow keys move, space chooses a cell.`);
    board.innerHTML = square.flat().map((_, i) => `<button type="button" class="cell" data-i="${i}" tabindex="${i ? -1 : 0}"></button>`).join("");
    cells = [...board.children];
  }

  const containing = () => list.filter(cols => [...picks].every(([r, c]) => cols[r] === c));
  const clashes = (r, c) => [...picks].filter(([pr, pc]) => pr === r || pc === c || square[pr][pc] === square[r][c]);

  function draw() {
    cells.forEach((b, i) => {
      const r = Math.floor(i / n), c = i % n, on = picks.get(r) === c, used = !on && clashes(r, c).length > 0;
      b.className = `cell${on ? " on" : used ? " used" : ""}`;
      b.textContent = square[r][c] + 1;
      b.setAttribute("aria-pressed", on);
      b.setAttribute("aria-label", `Row ${r + 1}, column ${c + 1}, number ${square[r][c] + 1}${used ? ", clashes with your choice" : ""}`);
    });
    const done = picks.size === n, type = done ? typeOf(square, [...Array(n).keys()].map(r => picks.get(r))) : -1;
    cards.forEach((li, j) => {
      li.className = j === type ? "here" : "";
      li.querySelector("b").textContent = totals[j];
      const word = totals[j] % 2 ? "odd" : "even", em = li.querySelector("em");
      em.textContent = word; em.className = word;
    });
    const t = tallies[n], seen = t.odd + t.even + t.mixed;
    $(".tally").innerHTML = `<b>${plural(seen, "square")}</b> of size ${n} so far: ${t.odd} all odd, ${t.even} all even, <b>${t.mixed} mixed</b>.`;
    $('[data-do="show"]').disabled = !list.length;
    $('[data-do="clear"]').disabled = !picks.size;
    report(type);
  }

  function report(type) {
    const all = verdict(totals), even = n % 2 === 0;
    let head, tail;
    if (!picks.size) {
      head = list.length ? `This square has ${plural(list.length, "transversal")}.` : "This square has no transversal at all.";
      tail = !even ? `The rule is for even sizes only. Here, at size ${n}, ${all === "mixed" ? "it fails: odd and even numbers occur together." : "the four numbers happen to agree."}`
        : all === "odd" ? "All four numbers are odd. The theorem says: all odd or all even, for every square of even size."
          : `All four numbers are even${list.length ? "" : " (zero is even)"}. The theorem says: all odd or all even, for every square of even size.`;
    } else if (type < 0) {
      const left = containing().length, one = picks.size === 1;
      head = `${picks.size} of ${n} cells chosen.${swapped ? " The clashing choice was taken back." : ""}`;
      tail = left ? `${plural(left, "transversal")} contain${left === 1 ? "s" : ""} ${one ? "this cell" : "these cells"}.`
        : `No transversal contains ${one ? "this cell" : "these cells"}. ${list.length ? "Take one back." : "This square has none."}`;
    } else {
      const total = totals[type], times = `Type ${TYPES[type]} occurs ${total === 1 ? "once" : `${total} times`}`;
      head = `A transversal, of type ${TYPES[type]}.`;
      tail = !even ? `${times}. At odd sizes this says nothing about the other types.`
        : total % 2 ? `${times}, an odd number. So the theorem guarantees an odd number of each other type, and none of them can be missing.`
          : `${times}, an even number. So the theorem forbids an odd number for any other type.`;
    }
    status.innerHTML = `<b>${head}</b><span>${tail}</span>`;
  }

  const actions = {
    fresh() { load(randomSquare(n)); draw(); },
    many() { for (let i = 0; i < 100; i += 1) load(randomSquare(n)); draw(); },
    show() {
      let from = picks.size === n ? [] : containing();
      if (!from.length) from = list.length > 1 && picks.size === n ? list.filter(cols => cols.some((c, r) => picks.get(r) !== c)) : list;
      picks = new Map(from[Math.floor(Math.random() * from.length)].map((c, r) => [r, c]));
      swapped = false; draw();
    },
    clear() { picks = new Map(); swapped = false; draw(); },
  };
  root.addEventListener("click", e => {
    const act = e.target.closest("[data-do]"), cell = e.target.closest(".cell");
    if (act) actions[act.dataset.do]();
    else if (cell) {
      const r = Math.floor(cell.dataset.i / n), c = cell.dataset.i % n;
      swapped = false;
      if (picks.get(r) === c) picks.delete(r);
      else { for (const [pr] of clashes(r, c)) { picks.delete(pr); swapped = true; } picks.set(r, c); }
      draw();
    }
  });
  root.addEventListener("change", e => {
    if (e.target.name !== "size") return;
    n = +e.target.value; load(n === 8 && !tallies[8].odd ? FIRST : randomSquare(n)); build(); draw();
  });
  board.addEventListener("keydown", e => {
    const i = cells.indexOf(e.target), r = Math.floor(i / n), c = i % n;
    const to = { ArrowLeft: c > 0 && i - 1, ArrowRight: c < n - 1 && i + 1, ArrowUp: r > 0 && i - n,
      ArrowDown: r < n - 1 && i + n, Home: r * n, End: r * n + n - 1 }[e.key];
    if (to === undefined) return;
    e.preventDefault();
    if (to === false) return;
    cells.forEach((b, j) => { b.tabIndex = j === to ? 0 : -1; });
    cells[to].focus();
  });

  $(`input[value="${n}"]`).checked = true;
  load(FIRST); build(); draw();
}
