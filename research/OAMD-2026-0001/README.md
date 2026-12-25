# A growth bound for switched systems, attained by equiangular lines

**Verified note** · Control theory · OAMD-2026-0001 · version 1 · 2026-12-25

A switched system applies one of n linear maps in d dimensions at each step, chosen by an adversary. Each map has an energy, between one and two times the squared length of the state. Every switch must at least halve the energy, except the switch to the next map in a cycle. We bound the growth per step of the squared length, under a condition on n and d. Equiangular lines that meet the Welch bound attain it: ten maps in five dimensions give exactly 9/10. The proof combines standard tools.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0001/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The setting is our own. The closest starting point in the literature is Theorem 3 of Jungers, Ahmadi, Parrilo and Roozbehani, A characterization of Lyapunov inequalities for stability of switched systems. It shows that comparisons that miss a switching sequence cannot guarantee stability in general.](https://arxiv.org/abs/1608.08311).

AI-generated. No human or peer review. No discovery is claimed.
