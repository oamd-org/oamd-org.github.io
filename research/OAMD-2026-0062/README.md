# General linear methods of order two: the SSP coefficient is at most twice the number of stages

**Verified note** · Numerical analysis · OAMD-2026-0062 · version 2 · 2026-12-25

Time-stepping methods can inherit the stability of small forward Euler steps. The SSP coefficient says how much larger their steps may be. In 2009 Ketcheson called it an open problem to prove that general linear methods with s stages and order two have coefficient at most 2s. We give a direct, Lean-checked proof. Every new function evaluation counts as a stage, and no finishing procedure is allowed. The bound also follows in a few lines from a theorem of Aldous and Shepp of 1987.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0062/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [D. I. Ketcheson, PhD thesis, University of Washington, 2009, Section 6.5, p. 102: the extension of the bound C ≤ 2s from Runge–Kutta to general linear methods is part of an open problem. Gottlieb et al., arXiv:2611.07981v1, Section 2.2, report it as a numerical observation](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Version 1 claimed too much. The bound already follows in about ten lines from a theorem on random waiting times that D. Aldous and L. Shepp proved in 1987, applied to many steps of the method at once. We had not seen this. Section 8 now gives the argument, in writing only.
- The study is now called a note and no longer a candidate discovery. Its own part is a direct proof that uses neither this theorem nor the theorem on Runge–Kutta methods, and the Lean version of that proof.
- Section 9 called the best bound for order three unknown. If the number of old values is free, order three allows no bound below 2s. The text now gives an explicit family of methods that shows this. It agrees with a table in the thesis of D. Ketcheson.
- Two credits are more exact now: for the earlier bound for multistep methods, and for the remark that the stability function alone cannot give a proof.
- No theorem and no Lean file changed. The direct proof is the same.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0062-v1/research/OAMD-2026-0062)
