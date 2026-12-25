// Interactive picture for OAMD-2026-0039. Plain JavaScript, no library, no network.
// Usage: import { mount } from "./demo.js"; mount(document.querySelector("#demo"));

const SVG = "http://www.w3.org/2000/svg";
const WIDTH = 480, HEIGHT = 340, NAMES = ["a", "b", "c"], LIMIT = 3;

const CSS = `
:host { display: block; font: 400 16px/1.45 Inter, system-ui, sans-serif;
  --page: #ffffff; --ink: #14181d; --grey: #5b6470; --rule: #d5d9de; --mute: #a9b0b8;
  --soft: #f6f7f9; --blue: #257de0; --orange: #f47230; --accent: #1f5fd0; color: var(--ink); }
@media (prefers-color-scheme: dark) { :host { --page: #101317; --ink: #eceef0; --grey: #a3abb5;
  --rule: #333940; --mute: #69727d; --soft: #161a1f; --blue: #338ced; --orange: #e76624;
  --accent: #7db0ff; } }
* { box-sizing: border-box; }
.controls { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 12px; }
button { font: inherit; min-height: 40px; padding: 6px 14px; color: var(--ink); cursor: pointer;
  background: var(--page); border: 1px solid var(--mute); border-radius: 6px; }
button:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.views { display: flex; flex-wrap: wrap; gap: 16px 32px; align-items: start; }
.views > div { flex: 1 1 280px; min-width: 0; }
.views > div:first-child { flex-grow: 1.6; }
svg { display: block; width: 100%; height: auto; }
#board { background: var(--soft); border-radius: 8px; touch-action: none; user-select: none; }
#board g { cursor: grab; outline: none; }
#board g:focus .focus { stroke: var(--accent); }
svg text { fill: var(--ink); font-size: 17px; font-weight: 600; }
svg text.quiet { fill: var(--grey); font-weight: 400; }
svg text.voter { fill: var(--page); }
table { border-collapse: collapse; width: 100%; margin-top: 8px; font-variant-numeric: tabular-nums; }
th, td { text-align: left; padding: 6px 8px 6px 0; border-bottom: 1px solid var(--rule); font-weight: 400; }
thead th { color: var(--grey); font-size: 14px; }
tbody th { font-weight: 600; }
p { margin: 12px 0 0; min-height: 3em; }
p.key { font-size: 14px; color: var(--grey); min-height: 0; margin-top: 8px; }
`;

// Candidates a, b, c and three voters, as points of the board.
const START = {
  cycle: { candidates: [[120, 90], [350, 110], [230, 280]], voters: [[205, 110], [310, 180], [185, 205]] },
  bad: { candidates: [[232, 170], [322, 170], [60, 60]], voters: [[187, 170], [278, 170], [456, 170]] },
};

/** All that the rule and its judge need: rankings, lottery, median distances and the ratio. */
export function evaluate({ candidates, voters }) {
  const distance = voters.map((v) => candidates.map((c) => Math.hypot(v[0] - c[0], v[1] - c[1])));
  const rankings = distance.map((row) => [0, 1, 2].sort((i, j) => row[i] - row[j] || i - j));
  const beats = (i, j) => rankings.filter((r) => r.indexOf(i) < r.indexOf(j)).length >= 2;
  const winner = [0, 1, 2].find((i) => [0, 1, 2].every((j) => j === i || beats(i, j)));
  const lottery = [0, 1, 2].map((i) => (winner === undefined ? 1 / 3 : i === winner ? 1 : 0));
  const median = candidates.map((_, i) => distance.map((row) => row[i]).sort((x, y) => x - y)[1]);
  const least = Math.min(...median);
  const cost = lottery.reduce((sum, p, i) => sum + p * median[i], 0);
  const ratio = least < 1e-9 ? 1 : cost / least;
  return { rankings, winner, lottery, median, best: median.indexOf(least), ratio };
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
    <div class="controls"><button type="button" data-set="cycle">A cycle</button><button
      type="button" data-set="bad">A bad case</button><button type="button"
      data-set="random">Random</button></div>
    <div class="views">
      <div><svg id="board" viewBox="0 0 ${WIDTH} ${HEIGHT}" role="group"
        aria-label="Map with three candidates and three voters"></svg>
        <p class="key">Each circle reaches two of the three voters. Blue: around the best candidate.
        Orange, dashed: around candidates that the rule may pick.</p></div>
      <div><svg id="meter" viewBox="0 0 320 84" role="img"></svg>
        <table><thead><tr><th>Candidate</th><th>Median distance</th><th>Chance</th></tr></thead>
        <tbody></tbody></table><p aria-live="polite"></p></div>
    </div>`;
  const find = (selector) => root.querySelector(selector);
  const board = find("#board");
  let points = structuredClone(START.cycle);

  const circles = NAMES.map(() => element(board, "circle", { fill: "none" }));
  const items = [];
  for (const kind of ["candidates", "voters"]) {
    for (let i = 0; i < 3; i += 1) {
      const candidate = kind === "candidates";
      const group = element(board, "g", { tabindex: 0, role: "button",
        "aria-roledescription": "movable point" });
      element(group, "circle", { r: 24, fill: "transparent" });
      if (candidate) {
        element(group, "rect", { class: "focus", x: -16, y: -16, width: 32, height: 32, rx: 7,
          fill: "var(--page)", stroke: "var(--ink)", "stroke-width": 2.5 });
      } else {
        element(group, "circle", { class: "focus", r: 13, fill: "var(--ink)", stroke: "var(--soft)",
          "stroke-width": 3 });
      }
      element(group, "text", { y: 6, "text-anchor": "middle", class: candidate ? "" : "voter" },
        candidate ? NAMES[i] : String(i + 1));
      items.push({ group, kind, i });
      group.addEventListener("keydown", (event) => {
        const step = event.shiftKey ? 2 : 10;
        const move = { ArrowLeft: [-step, 0], ArrowRight: [step, 0], ArrowUp: [0, -step], ArrowDown: [0, step] }[event.key];
        if (!move) return;
        event.preventDefault();
        const [x, y] = points[kind][i];
        place(kind, i, x + move[0], y + move[1]);
      });
      group.addEventListener("pointerdown", (event) => {
        event.preventDefault();
        group.focus({ preventScroll: true });
        group.setPointerCapture(event.pointerId);
      });
      group.addEventListener("pointermove", (event) => {
        if (!group.hasPointerCapture(event.pointerId)) return;
        const box = board.getBoundingClientRect();
        place(kind, i, ((event.clientX - box.left) / box.width) * WIDTH,
          ((event.clientY - box.top) / box.height) * HEIGHT);
      });
    }
  }

  function place(kind, i, x, y) {
    points[kind][i] = [Math.min(Math.max(x, 18), WIDTH - 18), Math.min(Math.max(y, 18), HEIGHT - 18)];
    draw();
  }

  function draw() {
    const now = evaluate(points);
    items.forEach(({ group, kind, i }) => {
      const [x, y] = points[kind][i];
      group.setAttribute("transform", `translate(${x} ${y})`);
      const what = kind === "candidates" ? `Candidate ${NAMES[i]}`
        : `Voter ${i + 1}, ranking ${now.rankings[i].map((j) => NAMES[j]).join(", ")}`;
      group.setAttribute("aria-label", `${what}. Move with the arrow keys.`);
    });
    circles.forEach((circle, i) => {             // the circle around a candidate holds two voters
      const chosen = now.lottery[i] > 0, best = i === now.best;
      circle.setAttribute("cx", points.candidates[i][0]);
      circle.setAttribute("cy", points.candidates[i][1]);
      circle.setAttribute("r", now.median[i]);
      circle.setAttribute("stroke", best ? "var(--blue)" : chosen ? "var(--orange)" : "none");
      circle.setAttribute("stroke-width", best ? 3 : 2);
      circle.setAttribute("stroke-dasharray", best ? "none" : "7 5");
    });
    const least = now.median[now.best];
    find("tbody").replaceChildren(...NAMES.map((name, i) => {
      const row = document.createElement("tr");
      const times = least < 1e-9 ? "" : `${(now.median[i] / least).toFixed(2)} × best`;
      const chance = { 0: "0" }[now.lottery[i]] ?? (now.lottery[i] === 1 ? "1" : "1/3");
      [name, i === now.best ? "best" : times, chance].forEach((value, column) => {
        const cell = document.createElement(column ? "td" : "th");
        if (!column) cell.scope = "row";
        cell.textContent = value;
        row.append(cell);
      });
      return row;
    }));
    const meter = find("#meter");
    const x = (ratio) => 12 + (296 * (ratio - 1)) / (LIMIT - 1);
    meter.replaceChildren();
    element(meter, "text", { x: 0, y: 18 }, `Rule: ${now.ratio.toFixed(2)} × best`);
    element(meter, "text", { x: 320, y: 18, "text-anchor": "end", class: "quiet" }, "never above 3");
    element(meter, "rect", { x: 12, y: 34, width: 296, height: 12, rx: 6, fill: "var(--rule)" });
    element(meter, "rect", { x: 12, y: 34, width: Math.max(x(now.ratio) - 12, 0), height: 12, rx: 6,
      fill: "var(--orange)" });
    element(meter, "circle", { cx: x(now.ratio), cy: 40, r: 10, fill: "var(--orange)",
      stroke: "var(--page)", "stroke-width": 3 });
    for (const mark of [1, 2, 3]) {
      element(meter, "text", { x: x(mark), y: 74, "text-anchor": "middle", class: "quiet" }, String(mark));
    }
    meter.setAttribute("aria-label", `The rule costs ${now.ratio.toFixed(2)} times the best median distance.`);
    find("p[aria-live]").textContent = now.winner === undefined
      ? "The majorities form a cycle, so the rule draws one of the three candidates at random."
      : `Candidate ${NAMES[now.winner]} beats both others in majority votes, so the rule picks ${NAMES[now.winner]}.`;
  }

  root.querySelectorAll("button").forEach((button) => button.addEventListener("click", () => {
    const spot = () => [30 + Math.random() * (WIDTH - 60), 30 + Math.random() * (HEIGHT - 60)];
    points = button.dataset.set === "random"
      ? { candidates: [spot(), spot(), spot()], voters: [spot(), spot(), spot()] }
      : structuredClone(START[button.dataset.set]);
    draw();
  }));
  draw();
}
