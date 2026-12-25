# When more than n sets of odd size k force five odd intersections

**Candidate discovery** · Extremal combinatorics · OAMD-2026-0085 · version 2 · 2026-12-25

A town with n people has more than n different clubs, all with k members, where k is odd. J. O'Neill proved that at least three pairs of clubs share an odd number of members. The same paper asks whether there are at least four such pairs for k = 3 and at least five for larger k. If k ≡ 1 (mod 4), five are forced for every n. If k ≡ 3 (mod 4), three can be enough. For k = 3 O'Neill's paper contains an example.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0085/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. O'Neill, A short note on supersaturation for oddtown and eventown, Discrete Applied Mathematics 334 (2023) 63-67; Problem 3 on p. 7 of arXiv:2109.09925v2](https://arxiv.org/abs/2109.09925v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- Steps 1 to 3 of the first proof are a special case of a known theorem, the classification by E. H. Brown (1972) of quadratic forms with values modulo 4. An expert gets Theorem A and the condition on n in Theorem C from it in about ten lines each. The text had only called the tools standard. It now names the theorem. The families of Theorem B do not follow from it.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0085-v1/research/OAMD-2026-0085)
