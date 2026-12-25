# The sharp second Hankel bound for nonpositive alpha

**Candidate discovery** · Complex analysis · OAMD-2026-0002 · version 3 · 2026-12-25

Alpha-convex functions are analytic functions on the unit disk. A 2026 preprint conjectured how large the coefficient combination a₂a₄ − a₃² can be, for every real alpha except three. For every alpha below −2 we prove the conjectured value and construct a function that reaches it. Strictly between −2 and 0 the formula is too large wherever it is defined: known results quickly give the true maximum, 1.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0002/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bravo, Carrasco, Hernández and Venegas, conjecture on p. 12 of arXiv:2606.21574v2](https://arxiv.org/abs/2606.21574v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 3, 2026-12-25**

- The study presented as its own finding that for alpha < -2 every input with positive real part comes from an alpha-convex function. This follows in a few lines from classical theorems: one of Marx (1932) and Strohhäcker (1933), or one of Miller and Mocanu. We found the consequence nowhere in print. The text now says so and gives the arguments.
- One more step of the proof below -2, the maximum at a fixed radius, is a known theorem of Choi, Kim and Sugawa (2007). The text now says so.
- The page on earlier work now names two papers on negative alpha that we could not open.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text used several words of the field without explaining them. It now says what alpha-convex, starlike and convex functions are and that the quantity in the title is a determinant.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v2/research/OAMD-2026-0002), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0002-v1/research/OAMD-2026-0002)
