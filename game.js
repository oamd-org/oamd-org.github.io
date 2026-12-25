// The grid game on the home page. The board is already in the page; this file only makes it move.
// Rule of study OAMD-2026-0024: a filled square fills an empty one when that is the only empty square within k steps of it.
export function play(figure) {
  const rows = 6, cols = 10, size = rows * cols;
  const $ = (selector) => figure.querySelector(selector);
  const board = $(".board"), cells = [...board.querySelectorAll("rect")], state = $(".state"), arrow = $(".move");
  const steps = $("select"), button = $('[data-do="play"]');
  const row = (i) => Math.floor(i / cols), col = (i) => i % cols;
  const all = cells.map((_, i) => i);
  const reach = (i, k) => all.filter((j) => j !== i && Math.abs(row(i) - row(j)) + Math.abs(col(i) - col(j)) <= k);
  const calm = matchMedia("(prefers-reduced-motion: reduce)");
  const squares = (n) => `${n} square${n === 1 ? "" : "s"}`;
  let k = 2, start, filled, timer = 0;

  const first = () => new Set(all.filter((i) => col(i) < 2 && i !== 51));       // the 11 squares of the question
  const solution = () => new Set(all.filter((i) => col(i) < k));                // k times 6 squares, the fewest possible
  const next = () => {
    for (const i of filled) {
      const open = reach(i, k).filter((j) => !filled.has(j));
      if (open.length === 1) return [i, open[0]];
    }
    return null;
  };
  const say = (text) => { state.textContent = text; };
  function draw(move) {
    cells.forEach((cell, i) => {
      cell.classList.toggle("start", start.has(i));
      cell.classList.toggle("full", filled.has(i) && !start.has(i));
      cell.classList.toggle("now", move?.[1] === i);
      cell.setAttribute("aria-pressed", start.has(i));
      cell.setAttribute("aria-label", `Row ${row(i) + 1}, column ${col(i) + 1}, ${filled.has(i) ? "filled" : "empty"}`);
    });
    arrow.classList.toggle("on", Boolean(move));
    if (move) {
      const [a, b] = move.map((i) => [col(i) + 0.5, row(i) + 0.5]);
      for (const path of arrow.querySelectorAll("path")) path.setAttribute("d", `M${a}L${b}`);
      arrow.querySelector("circle").setAttribute("cx", a[0]); arrow.querySelector("circle").setAttribute("cy", a[1]);
    }
  }
  function stop() { clearTimeout(timer); timer = 0; button.textContent = "Play"; }
  function begin(from, text) {
    stop(); start = from; filled = new Set(from); draw();
    say(text || `${squares(start.size)} filled at the start.`);
  }
  function end() {
    stop(); draw();
    const left = size - filled.size, fewest = k * rows;
    if (left) say(`Stuck. ${squares(left)} ${left === 1 ? "stays" : "stay"} empty. This grid needs at least ${fewest} squares, and our study proves it.${start.size < fewest ? " Choose an empty square to add one." : " Try other places."}`);
    else say(`All ${size} squares are filled, from ${start.size}. ${start.size === fewest ? "Fewer can never do it, and our study proves that." : `It can be done with ${fewest}.`}`);
  }
  function step() {
    const move = next();
    if (!move) return end();
    filled.add(move[1]); draw(move);
    say(`${filled.size} of ${size} squares are filled.`);
    timer = setTimeout(step, 90);
  }
  function run() {
    if (timer) { stop(); return; }
    if (!next()) filled = new Set(start);
    button.textContent = "Pause";
    if (calm.matches) { for (let move; (move = next());) filled.add(move[1]); end(); } else step();
  }

  const actions = {
    play: run,
    reset: () => { k = 2; steps.value = "2"; begin(first(), "11 squares are filled. Press Play, or choose squares to change the start."); },
    solve: () => begin(solution(), `${squares(k * rows)}, the fewest possible. Press Play.`),
    clear: () => begin(new Set(), "Choose squares for your own start, then press Play."),
  };
  for (const node of figure.querySelectorAll("[data-do]")) node.addEventListener("click", () => actions[node.dataset.do]());
  steps.addEventListener("change", () => { k = Number(steps.value); begin(start, `Now every square reaches ${k} step${k === 1 ? "" : "s"}. This grid then needs at least ${k * rows} squares.`); });
  const choose = (i) => { const from = new Set(start); if (!from.delete(i)) from.add(i); begin(from); };
  // One square at a time takes part in the tab order; the arrow keys move between them.
  board.setAttribute("role", "group");
  board.setAttribute("aria-label", `Grid of ${rows} rows and ${cols} columns. The arrow keys move, space fills or empties a square of the start.`);
  let at = 0;
  const go = (i) => { cells[at].setAttribute("tabindex", "-1"); at = i; cells[at].setAttribute("tabindex", "0"); };
  cells.forEach((cell, i) => {
    cell.setAttribute("role", "button"); cell.setAttribute("tabindex", i ? "-1" : "0");
    cell.addEventListener("click", () => { go(i); choose(i); });
  });
  board.addEventListener("keydown", (event) => {
    if (event.ctrlKey || event.metaKey || event.altKey) return;
    const to = { ArrowLeft: col(at) ? at - 1 : at, ArrowRight: col(at) < cols - 1 ? at + 1 : at, ArrowUp: row(at) ? at - cols : at,
      ArrowDown: row(at) < rows - 1 ? at + cols : at, Home: row(at) * cols, End: row(at) * cols + cols - 1 }[event.key];
    if (to !== undefined) { go(to); cells[at].focus(); } else if (event.key === " " || event.key === "Enter") choose(at); else return;
    event.preventDefault();
  });
  start = first(); filled = new Set(start); draw();
  figure.classList.add("ready");
}
