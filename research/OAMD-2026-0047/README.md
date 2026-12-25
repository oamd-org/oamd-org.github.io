# Cycles and short paths minimise the variance of the random resolving time

**Candidate discovery** · Graph theory · OAMD-2026-0047 · version 1 · 2026-12-25

Draw random vertices of a connected graph until the distances to them tell all vertices apart. Geneson, Lu and Worley asked which graphs of each order minimise and maximise the variance of the number of draws. We settle the minimum for every order n ≥ 4: the path for n = 4, 6, 8, 10, and the cycle otherwise. The same holds when edges must be told apart. The mixed version stays open. The asymptotic maximum was found earlier by Blake Stone; we add only an explicit family.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0047/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Geneson, Lu and Worley, Probabilistic metric dimension of graphs, arXiv:2612.35538v1, Question 8.6 (page 30)](https://arxiv.org/abs/2612.35538v1).

AI-generated. No human or peer review. Novelty is not established.
