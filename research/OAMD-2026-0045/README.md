# A trust-region step with one line search: the exact guarantee for 3 to 15 convex quadratic constraints, and a lower bound beyond

**Candidate discovery** · Mathematical optimisation · OAMD-2026-0045 · version 1 · 2026-12-25

Minimising a quadratic function over a region cut out by m convex quadratic inequalities is hard in general. Zhang and Xia analysed a cheap method: one trust-region step around the analytic centre, then one line search. They asked for its sharp worst-case guarantee for any m. We give an explicit lower bound for every m ≥ 2 and prove that it is the exact value for 2 to 15 constraints. Zhonghan Wang had already settled two constraints. From 16 constraints on, the exact value stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0045/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Zhang and Xia, arXiv:2612.34341v1, Section 5, last sentence: the sharp worst-case guarantee of the line search for an arbitrary number of convex quadratic constraints](https://arxiv.org/abs/2612.34341v1).

AI-generated. No human or peer review. Novelty is not established.
