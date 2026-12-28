// OAMD website. Everything here is an extra: each page can be read in full without JavaScript.
const $ = (selector, root = document) => root.querySelector(selector);
const $$ = (selector, root = document) => [...root.querySelectorAll(selector)];
// Normalize punctuation on both sides so pasted titles and OAMD identifiers match.
const fold = (text) => text.toLowerCase().normalize("NFD").replace(/[-‐‑‒–—]/g, " ").replace(/[‘’]/g, "'").replace(/[\u0300-\u036f]/g, "").replace(/ø/g, "o").replace(/ł/g, "l").replace(/ß/g, "ss");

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

// ---- search and subjects on the page Results --------------------------------------------
const tools = $(".tools");
if (tools) {
  const query = $("#q"), area = $("#area"), none = $(".none"), groups = $$(".group");
  const rows = $$(".list > li").map((node) => ({ node, text: fold(`${node.textContent} ${node.dataset.words}`) }));
  const start = new URLSearchParams(location.search);
  query.value = start.get("q") || "";
  if ([...area.options].some((o) => o.value === start.get("area"))) area.value = start.get("area");
  const apply = (event) => {
    const words = terms(query.value);
    for (const { node, text } of rows) node.hidden = !((!area.value || node.dataset.area === area.value) && words.every((word) => text.includes(word)));
    for (const group of groups) group.hidden = !$("li:not([hidden])", group);
    none.hidden = groups.some((group) => !group.hidden);
    if (event) {
      const state = new URLSearchParams(Object.entries({ q: query.value.trim(), area: area.value }).filter(([, v]) => v));
      history.replaceState(null, "", `${location.pathname}${state.size ? `?${state}` : ""}`);
    }
  };
  query.addEventListener("input", apply);
  area.addEventListener("change", apply);
  tools.hidden = false;
  apply();
}

// ---- interactive figures: loaded when they come near the screen -----------------------------
const near = new IntersectionObserver((entries) => {
  for (const { target, isIntersecting } of entries) {
    if (!isIntersecting) continue;
    near.unobserve(target);
    import(new URL(target.dataset.demo, document.baseURI).href)
      .then(({ mount }) => mount(target))
      .catch(() => target.closest(".try")?.setAttribute("hidden", ""));
  }
}, { rootMargin: "1200px" });
for (const demo of $$("[data-demo]")) {
  demo.closest(".try")?.removeAttribute("hidden");
  near.observe(demo);
}

// ---- an address that points to a folded part opens it ------------------------------------------
const unfold = () => { const part = document.getElementById(decodeURIComponent(location.hash.slice(1))); if (part?.matches("details")) part.open = true; };
unfold();
addEventListener("hashchange", unfold);

// ---- mark the current section in the table of contents ----------------------------------------
const links = new Map($$(".toc ol ol a").map((a) => [decodeURIComponent(a.hash.slice(1)), a]));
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
