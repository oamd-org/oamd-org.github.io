# Power metrics keep the Cauchy–Schwarz quadruple inequality

**Candidate discovery** · Metric geometry · OAMD-2026-0054 · version 2 · 2026-12-25

The quadruple inequality is the Cauchy–Schwarz inequality written with the six distances of four points. Statisticians use such inequalities to bound how fast averages converge in spaces without addition. Christof Schötz asked whether the inequality survives when the distance d is replaced by a power dᵃ with ½ < a < 1. It does, in every metric space. We also find four best constants from a later paper: 2 and 1 for powers, 4 and 2 for a wider class. For CAT(0) spaces the first answer was already known.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0054/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [C. Schötz, arXiv:1812.08037v5, Section 3.3, p. 17 (question after Theorem 3), and arXiv:2307.01361v5, Section 5.4, p. 20 (constants for future work)](https://arxiv.org/abs/1812.08037v5).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- Two sentences called this study a "note". On this site a note claims no discovery, but this study is a candidate discovery. They now say "study".
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0054-v1/research/OAMD-2026-0054)
