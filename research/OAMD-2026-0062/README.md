# General linear methods of order two: the SSP coefficient is at most twice the number of stages

**Candidate discovery** · Numerical analysis · OAMD-2026-0062 · version 1 · 2026-12-25

Time-stepping methods can inherit the stability of small forward Euler steps. The SSP coefficient says how much larger their steps may be. In 2009 Ketcheson called it an open problem to prove that general linear methods with s stages and order two have coefficient at most 2s. For Runge–Kutta methods others proved this in 2026. We give a direct, Lean-checked proof for general linear methods. Every new function evaluation counts as a stage, and no finishing procedure is allowed. It also follows from the Runge–Kutta theorem in half a page.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0062/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [D. I. Ketcheson, PhD thesis, University of Washington, 2009, Section 6.5, p. 102: the extension of the bound C ≤ 2s from Runge–Kutta to general linear methods is part of an open problem. Gottlieb et al., arXiv:2611.07981v1, Section 2.2, report it as a numerical observation](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf).

AI-generated. No human or peer review. Novelty is not established.
