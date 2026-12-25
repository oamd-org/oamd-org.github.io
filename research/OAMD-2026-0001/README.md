# A growth bound for switched systems, attained by equiangular lines

**Verified note** · Control theory · OAMD-2026-0001 · version 2 · 2026-12-25

In a switched system, an adversary applies one of n linear maps in d dimensions at each step. Each map has a quadratic energy, between one and two times the squared length. Every step must at least halve the energy, repeated maps included, except steps to the next map in a cycle. Under a condition on n and d, we bound the squared length's long-run growth per step. Equiangular lines that meet the Welch bound attain it: ten maps in five dimensions give exactly 9/10. The proof combines standard tools.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0001/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The setting is our own. The closest starting point in the literature is Theorem 3 of Jungers, Ahmadi, Parrilo and Roozbehani, A characterization of Lyapunov inequalities for stability of switched systems. It shows that comparisons that miss a switching sequence cannot guarantee stability in general.](https://arxiv.org/abs/1608.08311).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The short summary and the one-line description left out two conditions. Each energy must be a quadratic form, and repeating a map must also halve the energy. If either condition is dropped, the bound is false, for example for ten maps in five dimensions. Both texts now state the two conditions, and so does the first paragraph of the paper. The theorems always stated them.
- The summary and the introduction spoke of the growth per step. They now say that the bound is for the long run. A single step can keep the whole squared length, for example for ten maps in five dimensions.
- The headline formula now says that it is for n > d. The remark that nothing is lost when there is room for perpendicular directions now says that it is for at least two maps.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0001-v1/research/OAMD-2026-0001)
