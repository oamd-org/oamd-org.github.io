# A conjectured Schwarzian norm fails: by known theorems for n ≤ 3, and by a Lean-checked proof for n ≥ 4

**Verified note** · Complex analysis · OAMD-2026-0023 · version 3 · 2026-12-25

The Schwarzian norm is a measure of how far an analytic function on the unit disc is from a Möbius map. A 2026 preprint conjectured its largest value among 1/n-convex functions. That value is too small for every n ≥ 1. For n = 1 this is classical, and for n = 2, 3 it follows from the preprint's own Theorem 2. For n = 2, z/√(1−z²) has norm 3, not at most 5/2. We add a proof for n ≥ 4, checked in Lean. The true maximum is unknown.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0023/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bravo, Carrasco, Hernández and Venegas, conjecture on p. 11 of arXiv:2606.21574v2](https://arxiv.org/abs/2606.21574v2).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- Section 9 and the page on earlier work said that the functions of Section 4 with α = 1 are the maps onto parallel strips, and the only convex functions with the value 2 at a point of the disc. Both statements are true only up to rotation. The text now says so.
- The inequality for the coefficients of convex functions that the upper bound uses is now credited to Hummel, with a shorter proof by Trimble, as in the paper of Chuaqui, Duren and Osgood.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0023-v2/research/OAMD-2026-0023), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0023-v1/research/OAMD-2026-0023)
