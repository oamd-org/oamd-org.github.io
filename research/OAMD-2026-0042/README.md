# The best block coefficient for the average modulus of a sectorial matrix

**Verified note** · Matrix analysis · OAMD-2026-0042 · version 2 · 2026-12-25

How far must the average of |T| and |T*| be enlarged to control a matrix T in block form? For matrices with numerical range in a sector of half-angle α < 90°, Alakhrass gave factors for power means of order p ≥ 1. Others showed they are not optimal for α > 0. For p = 1, √(1+sin²α) is enough by Drury's theorem. We give a Lean-checked proof and a 2×2 matrix that needs this factor. The case p > 1 is not settled here. This is not a discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0042/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Alakhrass, Triangle Inequalities for Sectorial Matrix Sums, arXiv:2612.03832v1, Remark 5.1: optimality of the finite-p coefficient](https://arxiv.org/abs/2612.03832v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- For p = 2, Section 10 gave only a numerical estimate. Another study of this collection, OAMD-2026-0053, determines the best coefficient, and the section now says so.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0042-v1/research/OAMD-2026-0042)
