# One trust-region step and one line search on a polytope: explicit two-sided bounds for the worst case

**Verified note** · Mathematical optimisation · OAMD-2026-0097 · version 2 · 2026-12-25

A sequel to our study OAMD-2026-0045 on a cheap method of Zhang and Xia for minimising a quadratic function: one trust-region step around the analytic centre, then one line search. That study treats m convex quadratic inequalities. Here we ask what happens on a polytope with m linear ones, where a larger ellipsoid fits. The worst-case guarantee is at least the earlier bound for m−1 quadratic inequalities. Explicit examples show that this is right to leading order. The exact value stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0097/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own follow-up to OAMD-2026-0045: the same method for linear inequalities. The question for convex quadratic constraints is from Zhang and Xia, arXiv:2612.34341v1, Section 5.](https://oamd-org.github.io/research/OAMD-2026-0045/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The text said that the exact guarantee is not known for any number of inequalities. For two inequalities it is known, and it is 1. The sentence now starts at three.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0097-v1/research/OAMD-2026-0097)
