# Irreducible counterexamples to a conjecture on doubly stochastic matrices

**Verified note** · Matrix analysis · OAMD-2026-0092 · version 2 · 2026-12-25

Which symmetric doubly stochastic matrices can be recovered from their eigenvalues, up to renaming the places? Mourad and Abbas conjectured that those with positive trace lie on certain line segments. This was already refuted by matrices that split into blocks, and for odd orders from five by He with irreducible ones. We give irreducible counterexamples in every order from four on, which is the least possible, with a proof in Lean. A second part extends a known answer about graphs. This is not a discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0092/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [B. Mourad and H. Abbas, arXiv:1310.1273v1 (2013), Section 5, Conjecture 5.1 and open question (1); published in Linear and Multilinear Algebra 63 (2015), 869–881](https://arxiv.org/abs/1310.1273v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- For t between 0 and 1/n, the matrix in Theorem 1(a) lies on the segment from the starting matrix to the matrix of He, and the same argument works for it. The text had listed this case next to the even orders without saying so. The credit is now given.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0092-v1/research/OAMD-2026-0092)
