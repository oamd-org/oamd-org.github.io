# A growth bound for switched systems, attained by equiangular lines

**Verified note** · Control theory · OAMD-2026-0001 · version 3 · 2026-12-25

In a switched system, an adversary applies one of n linear maps in d dimensions at each step. Each map has a quadratic energy, between one and two times the squared length. Every step must at least halve the energy, repeated maps included, except steps to the next map in a cycle. Under a condition on n and d, we bound the squared length's long-run growth per step. Equiangular lines that meet the Welch bound attain it: ten maps in five dimensions give exactly 9/10. The proof combines standard tools.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0001/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [The setting is our own. The closest starting point in the literature is Theorem 3 of Jungers, Ahmadi, Parrilo and Roozbehani, A characterization of Lyapunov inequalities for stability of switched systems. It shows that comparisons that miss a switching sequence cannot guarantee stability in general.](https://arxiv.org/abs/1608.08311).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The page on the reviews said about the review of earlier work: “This session searched for earlier versions of the bound. It found the ingredients in the literature but no earlier statement of the general bound.” That was right, and it still holds. The page now says instead: “This session searched the literature and opened the cited sources. In the end it found the credits right and the statement on novelty cautious.”
- The page on the reviews said about the review of earlier work: “It could not open Welch's 1974 paper or that of Gurvits and Samorodnitsky.” That was wrong or not exact. It now says: “It has not read Welch's 1974 paper or that of Gurvits and Samorodnitsky.”
- The page on the reviews said about the review of the mathematics: “It asked for three wording changes, including one false line in the theorem table. All were made and it then passed the final text.” That counted only the changes for version 1. It now also names those for version 2 and a point that this review had missed.
- The page on AI systems did not name the session that reviewed the mathematics. It now does, and it says where the text uses wording from that session and from the session that searched the literature.
- The page on AI systems said only that the session that prepared the first version added the section on where the condition matters. The example there that gives S(n,d) ≥ 2^(−1/d) is older: it was already in the project's notes of 21 December 2026. The page now says so.
- No theorem, proof or Lean statement changed.

**Version 2, 2026-12-25**

- The short summary and the one-line description left out two conditions. Each energy must be a quadratic form, and repeating a map must also halve the energy. If either condition is dropped, the bound is false, for example for ten maps in five dimensions. Both texts now state the two conditions, and so does the first paragraph of the paper. The theorems always stated them.
- The summary and the introduction spoke of the growth per step. They now say that the bound is for the long run. A single step can keep the whole squared length, for example for ten maps in five dimensions.
- The headline formula now says that it is for n > d. The remark that nothing is lost when there is room for perpendicular directions now says that it is for at least two maps.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0001-v2/research/OAMD-2026-0001), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0001-v1/research/OAMD-2026-0001)
