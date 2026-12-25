# The sharp second Hankel bound for nonpositive alpha

**Verified note** · Complex analysis · OAMD-2026-0002 · version 5 · 2026-12-25

Alpha-convex functions are analytic functions on the unit disk. A 2026 preprint conjectured how large the coefficient combination a₂a₄ − a₃² can be, for every real alpha except three. For every alpha below −2 we prove the conjectured value and construct a function that reaches it. Strictly between −2 and 0 the formula is too large wherever it is defined: known results quickly give the true maximum, 1.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0002/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bravo, Carrasco, Hernández and Venegas, conjecture on p. 12 of arXiv:2606.21574v2](https://arxiv.org/abs/2606.21574v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 5, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “… then tried four false variants, which Lean rejected.” That was wrong or not exact. It now says: “… then tried four altered forms, which Lean rejected.”
- The page on the reviews said about the review of the mathematics: “It asked for eight changes, mostly to wording and credit.” That was wrong or not exact. It now says: “It asked for changes, mostly to wording and credit.”
- The page on the reviews said about the review of the mathematics: “It could not open five of the older papers cited.” That was wrong or not exact. It now says: “It could not open four of the papers cited, and it did not open some of the others.”
- The page on AI systems now says that later versions contain corrections by other AI sessions. It also names three sections in which some corrections are in the words of the session that checked the mathematics.
- No theorem, proof or Lean statement changed.

**Version 4, 2026-12-25**

- The study is now a note, not a candidate discovery. For alpha < -2 the proof combines known results: a theorem of Marx and Strohhäcker shows that every input occurs, and a theorem of Choi, Kim and Sugawa gives the maximum for a fixed first coefficient. What remains is a maximum over one real variable. We found nobody who had put these together.
- The page on earlier work said that we could not open the 1973 paper of Miller, Mocanu and Reade. We have now read it, and it does not contain these results.
- The page on earlier work now credits Dziok (2013), who took for granted that two special inputs occur.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The study presented as its own finding that for alpha < -2 every input with positive real part comes from an alpha-convex function. This follows in a few lines from classical theorems: one of Marx (1932) and Strohhäcker (1933), or one of Miller and Mocanu. We found the consequence nowhere in print. The text now says so and gives the arguments.
- One more step of the proof below -2, the maximum at a fixed radius, is a known theorem of Choi, Kim and Sugawa (2007). The text now says so.
- The page on earlier work now names two papers on negative alpha that we could not open.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text used several words of the field without explaining them. It now says what alpha-convex, starlike and convex functions are and that the quantity in the title is a determinant.
- No theorem, proof or Lean file changed.

Earlier versions: [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v4/research/OAMD-2026-0002), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v3/research/OAMD-2026-0002), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v2/research/OAMD-2026-0002), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v1/research/OAMD-2026-0002)
