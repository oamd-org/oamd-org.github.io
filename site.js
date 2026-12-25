// OAMD website. Everything here is an extra: each page can be read in full without JavaScript.
const $ = (selector, root = document) => root.querySelector(selector);
const $$ = (selector, root = document) => [...root.querySelectorAll(selector)];
const fold = (text) => text.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, "");

// The words of a search. "matrix" also finds "matrices", "graphs" also finds "graph".
const terms = (text) => fold(text).split(/\s+/).filter(Boolean).map((word) => {
  const root = word.replace(/(ices|ix|ex|ies|es|s|y)$/, "");
  return root.length > 3 ? root : word;
});
const make = (tag, props = {}, ...children) => {
  const node = Object.assign(document.createElement(tag), props);
  node.append(...children);
  return node;
};

// ---- copy buttons ----------------------------------------------------------------------
function copyButton(read) {
  const button = make("button", { type: "button", className: "copy", textContent: "Copy" });
  button.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(read());
      button.textContent = "Copied";
    } catch {
      button.textContent = "Copy failed";
    }
    setTimeout(() => { button.textContent = "Copy"; }, 1600);
  });
  return button;
}
for (const block of $$("pre[data-copy]")) {
  const box = make("div", { className: "copybox" });
  block.replaceWith(box);
  box.append(block, copyButton(() => block.textContent.trimEnd() + "\n"));
}
for (const listing of $$(".listing[data-copy]")) {
  const lines = $$("pre.src > code > span", listing);
  $(".bar", listing).append(copyButton(() => lines.map((line) => line.textContent).join("\n") + "\n"));
}

// ---- a click on a Lean line number puts it in the address -------------------------------
$("pre.src")?.addEventListener("click", (event) => {
  const line = event.target.closest("span[id]");
  if (line && event.clientX - line.getBoundingClientRect().left < 56) location.hash = line.id;
});

// ---- filters for the list of results ----------------------------------------------------
const filters = $(".filters");
if (filters) {
  const query = $("#q"), area = $("#area"), count = $(".count", filters), none = $(".none");
  const kinds = $$(".kinds button", filters);
  const rows = $$(".rows > .row").map((node) => ({ node, text: fold(`${node.textContent} ${node.dataset.words}`) }));
  const start = new URLSearchParams(location.search);
  let kind = start.get("kind") || "";
  query.value = start.get("q") || "";
  if ([...area.options].some((o) => o.value === start.get("area"))) area.value = start.get("area");
  const more = $("button.all"), narrow = matchMedia("(max-width: 640px)");
  let all = false;
  const apply = (event) => {
    const words = terms(query.value);
    const short = narrow.matches && !all && !kind && !area.value && !words.length && rows.length > 16;
    let shown = 0;
    for (const { node, text } of rows) {
      const keep = (!kind || node.dataset.kind === kind) && (!area.value || node.dataset.area === area.value)
        && words.every((word) => text.includes(word));
      node.hidden = !keep || (short && shown >= 12);
      shown += keep;
    }
    for (const button of kinds) button.setAttribute("aria-pressed", String(button.dataset.kind === kind));
    count.textContent = shown === rows.length ? "" : `${shown} of ${rows.length} studies`;
    none.hidden = shown > 0;
    more.hidden = !short;
    if (event) {
      const state = new URLSearchParams(Object.entries({ q: query.value.trim(), kind, area: area.value }).filter(([, v]) => v));
      history.replaceState(null, "", `${location.pathname}${state.size ? `?${state}` : ""}${location.hash}`);
    }
  };
  more.addEventListener("click", () => { all = true; apply(); $("h3 a", rows[12].node).focus({ preventScroll: true }); });
  narrow.addEventListener("change", () => apply());
  query.addEventListener("input", apply);
  area.addEventListener("change", apply);
  for (const button of kinds) button.addEventListener("click", (event) => { kind = button.dataset.kind; apply(event); });
  $("button", none).addEventListener("click", (event) => { query.value = area.value = kind = ""; apply(event); query.focus(); });
  filters.hidden = false;
  apply();
}

// ---- search box, opened with "/" --------------------------------------------------------
const home = new URL(".", import.meta.url);
let box;
async function openSearch() {
  if (!box) {
    const { studies, pages } = await import("./search-index.js");
    const entries = [
      ...studies.map((s) => ({ title: s.t, note: s.m || s.p, url: `research/${s.i}/index.html`, head: fold(`${s.t} ${s.m} ${s.i}`), text: fold(`${s.p} ${s.o} ${s.f} ${s.w} ${s.k}`) })),
      ...studies.flatMap((s) => s.l.map(([name, line]) => ({ title: name, code: true, note: `Lean theorem in ${s.i}`, url: `research/${s.i}/${line}`, head: fold(name), text: fold(`${s.t} ${s.m}`), late: 1 }))),
      ...pages.map(([title, url]) => ({ title, note: "Page", url, head: fold(title), text: "", late: 1 })),
    ];
    const input = make("input", { type: "search", placeholder: "Search studies and Lean theorems", autocomplete: "off", spellcheck: false });
    input.setAttribute("aria-label", "Search studies and Lean theorems");
    const list = make("ul", { tabIndex: -1 });
    const status = make("p", { className: "hint" });
    status.setAttribute("role", "status");
    box = make("dialog", { className: "search" }, input, list, status);
    box.setAttribute("aria-label", "Search");
    document.body.append(box);
    const show = () => {
      const words = terms(input.value);
      const found = entries
        .map((entry) => {
          const inHead = words.every((w) => entry.head.includes(w));
          return { entry, score: !words.length ? (entry.late ? 0 : 1) : inHead ? 3 : words.every((w) => `${entry.head} ${entry.text}`.includes(w)) ? 2 - (entry.late || 0) * 0.5 : 0 };
        })
        .filter(({ score }) => score)
        .sort((a, b) => b.score - a.score);
      list.replaceChildren(...found.slice(0, 40).map(({ entry }) => make("li", {},
        make("a", { href: new URL(entry.url, home).href },
          make(entry.code ? "code" : "strong", { textContent: entry.title }), make("span", { textContent: entry.note })))));
      status.textContent = found.length ? "Arrow keys to move, Enter to open, Esc to close" : "Nothing found. Try a topic, a study number or a theorem name.";
    };
    input.addEventListener("input", show);
    box.addEventListener("click", (event) => { if (event.target === box || event.target.closest("a")) box.close(); });
    box.addEventListener("keydown", (event) => {
      const stops = [input, ...$$("a", list)], at = stops.indexOf(document.activeElement);
      if (event.key === "ArrowDown" || event.key === "ArrowUp") {
        event.preventDefault();
        stops[(at + (event.key === "ArrowDown" ? 1 : -1) + stops.length) % stops.length].focus();
      } else if (event.key === "Escape") {
        event.preventDefault();
        box.close();
      } else if (event.key === "Enter" && at === 0 && stops[1]) {
        event.preventDefault();
        stops[1].click();
      }
    });
    box.refresh = () => { input.select(); show(); };
  }
  if (!box.open) box.showModal();
  box.refresh();
}
$(".find")?.addEventListener("click", (event) => { event.preventDefault(); openSearch(); });
document.addEventListener("keydown", (event) => {
  const typing = event.composedPath()[0].closest?.("input, textarea, select, [contenteditable]");
  const slash = event.key === "/" && !event.ctrlKey && !event.metaKey && !event.altKey;
  if ((slash && !typing) || (event.key === "k" && (event.ctrlKey || event.metaKey))) { event.preventDefault(); openSearch(); }
});

// ---- menus close on a click elsewhere or Escape ---------------------------------------------
const menus = $$(".drawer, .pop");
document.addEventListener("click", (event) => { for (const menu of menus) if (menu.open && !menu.contains(event.target)) menu.open = false; });
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape") for (const menu of menus) if (menu.open) { menu.open = false; $("summary", menu).focus(); }
});

// ---- the grid game on the home page ------------------------------------------------------------
const game = $(".game");
if (game) import("./game.js").then(({ play }) => play(game));

// ---- interactive figures: loaded when they come near the screen -----------------------------
const near = new IntersectionObserver((entries) => {
  for (const { target, isIntersecting } of entries) {
    if (!isIntersecting) continue;
    near.unobserve(target);
    import(new URL(target.dataset.demo, document.baseURI).href)
      .then(({ mount }) => mount(target))
      .catch(() => { target.closest(".try")?.setAttribute("hidden", ""); $$(".play").forEach((link) => { link.hidden = true; }); });
  }
}, { rootMargin: "400px" });
for (const demo of $$("[data-demo]")) {
  demo.closest(".try")?.removeAttribute("hidden");
  $$(".play").forEach((link) => { link.hidden = false; });
  near.observe(demo);
}

// ---- mark the current section in the table of contents ----------------------------------------
const links = new Map($$(".toc ol a").map((a) => [decodeURIComponent(a.hash.slice(1)), a]));
if (links.size) {
  const heads = [...links.keys()].map((id) => document.getElementById(id)).filter(Boolean);
  let waiting = false;
  const mark = () => {
    waiting = false;
    let now = null;
    for (const head of heads) if (head.getBoundingClientRect().top < 140) now = head;
    for (const [id, a] of links) {
      if (now && id === now.id) {
        if (!a.hasAttribute("aria-current")) {
          a.setAttribute("aria-current", "true");
          const frame = a.closest(".toc"), top = a.offsetTop - frame.clientHeight / 2;
          frame.scrollTo({ top });
        }
      } else a.removeAttribute("aria-current");
    }
  };
  addEventListener("scroll", () => { if (!waiting) { waiting = true; requestAnimationFrame(mark); } }, { passive: true });
  mark();
}

// ---- wide formulas: a little too wide are set smaller, much too wide break after a relation, the rest scroll ----
const formulas = $$(".eq");
const inline = $$(".paper .katex, .story .katex, figcaption .katex").filter((node) => !node.closest(".katex-display"));
function fit() {
  for (const box of formulas) { box.style.removeProperty("--fit"); box.classList.remove("wraps", "scrolls"); }
  for (const node of inline) node.style.fontSize = "";
  const ratios = formulas.map((box) => box.clientWidth / box.scrollWidth);
  const narrow = $("main").clientWidth < 760;
  const wide = !narrow ? [] : inline.map((node) => {
    const room = node.closest("p, li, td, figcaption, blockquote")?.getBoundingClientRect().right;
    const right = Math.max(...$$(".base", node).map((part) => part.getBoundingClientRect().right));
    return room && right > room + 1 ? (room - node.getBoundingClientRect().left) / (right - node.getBoundingClientRect().left) : 1;
  });
  const long = [];
  formulas.forEach((box, i) => {
    if (!ratios[i] || ratios[i] >= 1) return;
    if (ratios[i] >= 0.7) box.style.setProperty("--fit", Math.floor(ratios[i] * 98) / 100);
    else long.push(box);
  });
  for (const box of long) { box.classList.add("wraps"); box.style.setProperty("--fit", 0.94); }
  const left = long.map((box) => box.clientWidth / box.scrollWidth);
  long.forEach((box, i) => {
    if (left[i] >= 1) return;
    if (left[i] >= 0.74) { box.style.setProperty("--fit", Math.floor(left[i] * 92) / 100); return; }
    box.classList.replace("wraps", "scrolls");
    box.style.setProperty("--fit", 0.86);
  });
  wide.forEach((ratio, i) => { if (ratio < 1) inline[i].style.fontSize = `${Math.max(0.6, Math.floor(ratio * 104) / 100)}em`; });
}
if (formulas.length || inline.length) {
  let width = 0;
  document.fonts.ready.then(() => new ResizeObserver(([entry]) => {
    if (Math.abs(entry.contentRect.width - width) > 1) { width = entry.contentRect.width; fit(); }
  }).observe($("main")));
  for (const terms of $$(".terms")) terms.addEventListener("toggle", fit);
}
