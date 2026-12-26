// Ten points that break a conjecture: an interactive companion to OAMD-2026-0010.
// Usage:  import { mount } from "./demo.js";  mount(document.querySelector("#demo"));
// Plain JavaScript, no dependencies, no network. Styles live in a shadow root.

const POINTS = [...Array(10).keys()], left = v => v < 5;        // points 0 to 4 and 5 to 9 are the two blocks
const choose = (list, k) => (k === 0 ? [[]] : list.flatMap((v, i) => choose(list.slice(i + 1), k - 1).map(rest => [v, ...rest])));
const key = link => [...link].sort((a, b) => a - b).join("");
const ALL = choose(POINTS, 4);                                   // the 210 possible links
export const BLOCKS = ALL.filter(link => link.every(left) || !link.some(left)); // the ten links of the network
const JOIN = [0, 1, 5, 6];                                       // the eleventh link of the forbidden pattern
export const MISSING = ALL.filter(link => !BLOCKS.includes(link));
const HALVES = choose(POINTS, 5).filter(half => half.includes(0))  // each way to split the ten points, and the ten links of its full blocks
  .map(half => ({ half, links: [half, POINTS.filter(v => !half.includes(v))].flatMap(block => choose(block, 4)).map(key) }));

/** Does a network on ten points contain the pattern: two full blocks of five and a link with two points in each? */
export function hasPattern(links) {
  const have = new Set(links.map(key));
  return HALVES.some(({ half, links: full }) => full.every(k => have.has(k)) && links.some(link => link.filter(v => half.includes(v)).length === 2));
}
const evenSplit = link => link.filter(left).length === 2;        // two and two, or three and one
const plural = (n, word) => `${n} ${word}${n === 1 ? "" : "s"}`;

// ---------- drawing: a link is the region around its four points ----------
const W = 440, H = 212, R = 78, GAP = 60;                        // two pentagons whose flat sides face each other
const SIDE = R * Math.cos(Math.PI / 5);
const AT = POINTS.map(v => {
  const a = (-36 + 72 * (v % 5)) * Math.PI / 180, x = R * Math.cos(a) - GAP - SIDE;
  return [W / 2 + (left(v) ? x : -x), H / 2 + R * Math.sin(a)];
});

function region(link, rho) {
  const pts = link.map(v => AT[v]).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const chain = seq => {
    const out = [];
    for (const p of seq) {
      while (out.length > 1) {
        const [a, b] = out.slice(-2);
        if ((b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) > 0) break;
        out.pop();
      }
      out.push(p);
    }
    return out.slice(0, -1);
  };
  const hull = [...chain(pts), ...chain([...pts].reverse())], n = hull.length;
  if (n === 1) { const [x, y] = hull[0]; return `M${x - rho} ${y}a${rho} ${rho} 0 1 1 ${2 * rho} 0a${rho} ${rho} 0 1 1 ${-2 * rho} 0Z`; }
  const normal = hull.map(([x, y], i) => {
    const [u, v] = hull[(i + 1) % n], s = Math.hypot(u - x, v - y);
    return [(v - y) / s, (x - u) / s];
  });
  return `${hull.map(([x, y], i) => {
    const a = normal[(i + n - 1) % n], b = normal[i];
    return `${i ? "L" : "M"}${(x + rho * a[0]).toFixed(1)} ${(y + rho * a[1]).toFixed(1)}A${rho} ${rho} 0 0 1 ${(x + rho * b[0]).toFixed(1)} ${(y + rho * b[1]).toFixed(1)}`;
  }).join("")}Z`;
}
const blocks = BLOCKS.map(link => `<path class="block" d="${region(link, 15)}"/>`).join("");
const dots = AT.map(([x, y]) => `<circle class="dot" cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="6"/>`).join("");

const CSS = `
:host { display: block; --page:#fff; --ink:#14181d; --grey:#5b6470; --open:#e6eaef; --line:#c9d0d8;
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
.bar button.main { background: var(--accent); border-color: var(--accent); color: var(--on); }
.bar button:disabled { opacity: .45; cursor: default; }
.bar button:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
.scene { display: grid; grid-template-columns: minmax(0, 1fr) minmax(0, 440px); gap: 28px; align-items: start; }
h3 { font-size: 15px; font-weight: 600; margin: 0; line-height: 1.4; }
h3 span { display: block; font-weight: 400; color: var(--grey); font-size: 14px; }
svg { display: block; width: 100%; height: auto; overflow: visible; }
.block { fill: var(--grey); fill-opacity: .1; stroke: var(--grey); stroke-opacity: .45; stroke-width: 1.5; }
.link { fill: var(--grey); fill-opacity: .12; stroke: var(--ink); stroke-width: 2.5; stroke-linejoin: round; }
.link.bad, .join { fill: var(--orange); fill-opacity: .2; stroke: var(--orange); stroke-width: 3; }
.link.good { fill: var(--blue); fill-opacity: .16; stroke: var(--blue); stroke-width: 3; stroke-dasharray: 9 6; }
.dot { fill: var(--ink); stroke: var(--page); stroke-width: 2; }
.stage { position: relative; }
.point { appearance: none; border: 0; background: none; padding: 0; margin: 0; position: absolute; width: 44px; height: 44px; transform: translate(-50%, -50%);
  cursor: pointer; outline: none; display: grid; place-items: center; touch-action: manipulation; }
.point::before { content: ""; width: 20px; height: 20px; border-radius: 50%; border: 2px solid var(--ink); background: var(--page); transition: background-color .15s; }
.point:hover::before { box-shadow: 0 0 0 3px var(--line); }
.point.on::before { background: var(--ink); }
.point:focus-visible::before { box-shadow: 0 0 0 2px var(--page), 0 0 0 5px var(--accent); }
.status { margin: 12px 0 16px; min-height: 4.5em; } .status b { font-weight: 600; }
.status span { display: block; color: var(--grey); font-size: 15px; }
.kinds { display: grid; grid-template-columns: 1fr 1fr; gap: 20px 28px; }
.grid { display: grid; grid-template-columns: repeat(20, 1fr); gap: 3px; margin: 8px 0 6px; }
.grid i { aspect-ratio: 1; border-radius: 50%; background: var(--open); }
.grid i.bad { background: var(--orange); border-radius: 2px; } .grid i.good { background: var(--blue); }
.grid i.now { box-shadow: 0 0 0 2px var(--page), 0 0 0 4px var(--ink); }
.count { margin: 0; font-size: 15px; color: var(--grey); } .count b { color: var(--ink); font-weight: 600; }
.key { font-size: 14px; color: var(--grey); margin: 16px 0 0; }
@media (max-width: 600px) { .scene { grid-template-columns: minmax(0, 1fr); gap: 16px; } .pattern svg { max-width: 210px; }
  .pattern { display: grid; grid-template-columns: minmax(0, 1fr) 170px; gap: 12px; align-items: center; } .kinds { grid-template-columns: minmax(0, 1fr); } .status { min-height: 7.6em; } }
@media (prefers-reduced-motion: reduce) { .point::before { transition: none; } }
`;

export function mount(element) {
  const root = element.shadowRoot || element.attachShadow({ mode: "open" });
  const sheet = new CSSStyleSheet();
  sheet.replaceSync(CSS);
  root.adoptedStyleSheets = [sheet];
  const groups = [MISSING.filter(evenSplit), MISSING.filter(link => !evenSplit(link))];
  root.innerHTML = `<div class="wrap">
    <div class="bar"><button type="button" class="main" data-do="all">Test all ${MISSING.length} missing links</button><button type="button" data-do="reset">Reset</button></div>
    <div class="scene">
      <div class="pattern"><h3>The forbidden pattern<span>two full blocks and one link that takes two points of each</span></h3>
        <svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Two blocks of five points, joined by one link with two points in each block.">${blocks}<path class="join" d="${region(JOIN, 20)}"/>${dots}</svg></div>
      <div><h3>The network: two full blocks, two pieces<span>choose four points for a new link</span></h3>
        <div class="stage"><svg viewBox="0 0 ${W} ${H}" aria-hidden="true">${blocks}<path class="link" d=""/></svg>
        ${AT.map((_, v) => `<button type="button" class="point" data-v="${v}"></button>`).join("")}</div></div>
    </div>
    <p class="status" role="status"></p>
    <div class="kinds">${["Two points in each block", "Three in one block, one in the other"].map((name, g) =>
      `<div><h3>${name}</h3><div class="grid" aria-hidden="true">${groups[g].map(link => `<i data-link="${key(link)}"></i>`).join("")}</div><p class="count"></p></div>`).join("")}</div>
    <p class="key">In a full block every four of the five points are linked. Each link is tested alone, added to the ten links of the network.</p>
  </div>`;
  const $ = s => root.querySelector(s);
  const points = [...root.querySelectorAll(".point")], counts = [...root.querySelectorAll(".count")], shape = $(".link");
  points.forEach((b, v) => { b.style.left = `${100 * AT[v][0] / W}%`; b.style.top = `${100 * AT[v][1] / H}%`; });
  const lamp = new Map([...root.querySelectorAll("[data-link]")].map(i => [i.dataset.link, i]));
  const calm = matchMedia("(prefers-reduced-motion: reduce)");
  let chosen = [], tested = new Map(), timer = 0;                // tested: link -> does it complete the pattern?

  const test = link => { const k = key(link); if (!tested.has(k)) tested.set(k, hasPattern([...BLOCKS, link])); return tested.get(k); };

  function draw(speak = true) {
    const complete = chosen.length === 4, k = key(chosen), inside = complete && !lamp.has(k), bad = complete && !inside && tested.get(k);
    points.forEach((b, v) => {
      const on = chosen.includes(v);
      b.className = `point${on ? " on" : ""}`;
      b.setAttribute("aria-pressed", on);
      b.setAttribute("aria-label", `${left(v) ? "Left" : "Right"} block, point ${v % 5 + 1}`);
    });
    shape.setAttribute("d", chosen.length ? region(chosen, 20) : "");
    shape.setAttribute("class", `link${!complete || inside ? "" : bad ? " bad" : " good"}`);
    for (const [name, i] of lamp) i.className = `${tested.has(name) ? (tested.get(name) ? "bad" : "good") : ""}${complete && name === k ? " now" : ""}`;
    groups.forEach((group, g) => {
      const done = group.filter(link => tested.has(key(link))), hits = done.filter(link => tested.get(key(link))).length;
      counts[g].innerHTML = !done.length ? `${group.length} links, none tested yet`
        : [hits && `<b>${hits}</b> complete${hits === 1 ? "s" : ""} the pattern`, done.length - hits && `<b>${done.length - hits}</b> fit${done.length - hits === 1 ? "s" : ""}`].filter(Boolean).join(", ")
          + (done.length < group.length ? ` (${done.length} of ${group.length} tested)` : "");
    });
    $('[data-do="all"]').disabled = timer > 0 || tested.size === MISSING.length;
    if (speak) report(complete, inside, bad);
  }

  function report(complete, inside, bad) {
    let head, tail;
    if (complete) {
      head = inside ? "This link is already there." : bad ? "Forbidden: this link completes the pattern." : "It fits: the pattern does not appear.";
      tail = inside ? "All four points lie in one block, and the block is full. Take points from both blocks."
        : bad ? "Two points in each block, like the orange link in the pattern."
          : "The pattern needs two points in each block, not three and one. So the network was not full, and this link joins its two pieces.";
    } else if (chosen.length) {
      head = `${plural(chosen.length, "point")} chosen.`; tail = `${4 - chosen.length} more for a link.`;
    } else if (tested.size === MISSING.length) {
      const hits = [...tested.values()].filter(Boolean).length;
      head = `${hits} complete the pattern, ${MISSING.length - hits} fit.`;
      tail = "So this network is not full, and each link that fits joins its two pieces. The study proves that this always happens: a full network with at least one link is in one piece.";
    } else {
      head = "Is this network full?";
      tail = "Full means: the pattern is not there, but any further link would complete it.";
    }
    status(head, tail);
  }
  const status = (head, tail) => { $(".status").innerHTML = `<b>${head}</b><span>${tail}</span>`; };

  const stop = () => { clearTimeout(timer); timer = 0; };
  function run() {
    const rest = MISSING.filter(link => !tested.has(key(link)));
    if (calm.matches) { rest.forEach(test); draw(); return; }
    status("Testing.", "Each dot is one missing link.");
    const step = () => {
      if (!element.isConnected) { timer = 0; return; }
      const next = rest.splice(Math.floor(Math.random() * rest.length), 1)[0];
      if (!next) { timer = 0; chosen = []; draw(); return; }
      test(next); chosen = next;
      timer = setTimeout(step, rest.length > 193 ? 180 : 14);
      draw(false);
    };
    step();
  }

  root.addEventListener("click", e => {
    const act = e.target.closest("[data-do]")?.dataset.do, point = e.target.closest(".point");
    if (!act && !point) return;
    if (timer) { stop(); chosen = []; }
    if (act === "all") { chosen = []; run(); return; }
    if (act === "reset") { chosen = []; tested = new Map(); }
    else {
      const v = +point.dataset.v;
      if (chosen.includes(v)) chosen = chosen.filter(u => u !== v);
      else chosen = chosen.length === 4 ? [v] : [...chosen, v];
      if (chosen.length === 4 && lamp.has(key(chosen))) test(chosen);
    }
    draw();
  });
  // Arrow keys move to the nearest point in that direction; every point is also a tab stop.
  root.addEventListener("keydown", e => {
    const i = points.indexOf(e.target), d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (i < 0 || !d) return;
    e.preventDefault();
    let best = -1, least = Infinity;
    AT.forEach(([x, y], v) => {
      const dx = x - AT[i][0], dy = y - AT[i][1], ahead = dx * d[0] + dy * d[1], aside = Math.abs(dx * d[1]) + Math.abs(dy * d[0]);
      if (v !== i && ahead > 1 && ahead + 2 * aside < least) { best = v; least = ahead + 2 * aside; }
    });
    if (best >= 0) points[best].focus();
  });
  draw();
}
