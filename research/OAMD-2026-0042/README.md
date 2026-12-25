# The best block coefficient for the average modulus of a sectorial matrix

**Verified note** · Matrix analysis · OAMD-2026-0042 · version 3 · 2026-12-25

How far must the average of |T| and |T*| be enlarged to control a matrix T in block form? For matrices with numerical range in the sector |arg z| ≤ α < 90°, Alakhrass gave factors for power means of order p ≥ 1. Others showed they are not optimal for α > 0. For p = 1, √(1+sin²α) is enough by Drury's theorem. We give a Lean-checked proof and a 2×2 matrix that needs this factor. The case p > 1 is not settled here. No discovery is claimed.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0042/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [M. Alakhrass, Triangle Inequalities for Sectorial Matrix Sums, arXiv:2612.03832v1, Remark 5.1: optimality of the finite-p coefficient](https://arxiv.org/abs/2612.03832v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- Section 2 called c the best coefficient for sums, without a condition. As it stood, this claimed too much. Step 7 proves it for one coefficient that has to work for sums of every number of matrices of every size. Section 2 and Step 7 now say this. The table of Lean statements, the novelty text and the statement on the AI systems have the same condition now.
- The novelty text said that the note does not settle the best constant for a fixed number of matrices. This is true only for fewer matrices than Step 7 uses, for instance one. The text now says so.
- The one-line result and the two short summaries spoke of a sector without saying where its corner is. They now name the sector of Section 1, which has its corner at zero and lies around the positive real axis.
- The statement on the AI systems said that one session prepared the edition. This is true for the first version only.
- No theorem and no Lean file changed. The proofs are the same.

**Version 2, 2026-12-25**

- For p = 2, Section 10 gave only a numerical estimate. Another study of this collection, OAMD-2026-0053, determines the best coefficient, and the section now says so.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0042-v2/research/OAMD-2026-0042), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0042-v1/research/OAMD-2026-0042)
