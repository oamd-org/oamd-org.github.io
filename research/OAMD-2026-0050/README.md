# The best constant in an integral stability test with several delays

**Candidate discovery** · Delay differential equations · OAMD-2026-0050 · version 1 · 2026-12-25

For equations with n delayed terms, add up the strength each term gathers during its delay. A 2026 review asked whether solutions must decay when this total stays below 1, and for the best constant. For nonnegative bounded coefficients that do not fade out, and bounded delays, the answer is yes for n=1 and no for n≥2. The best constants for n=1,2,3 are 3/2, about 0.7483 and about 0.4845; for n≥4 it is 1/(n−1). Lean checks n≥4 for normalised equations.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0050/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Berezansky, Braverman and Domoshnitsky, arXiv:2601.03454v1, Section 6, second open problem (page 21)](https://arxiv.org/abs/2601.03454v1).

AI-generated. No human or peer review. Novelty is not established.
