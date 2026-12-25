# One multiplicity suffices for a quartic stability inequality

**Verified note** · Symmetric polynomial inequalities · OAMD-2026-0008 · version 2 · 2026-12-25

Add up all products of four of n ≥ 3 real numbers, where a number may be repeated. This total is at least a fixed multiple of the square of the sum of their squares. Which weights allow two extra terms in this bound? It suffices to test lists with two different values in one fixed pair of group sizes, using at most one square root. We give sharp weights. Much of the method is known and an unpublished 1980 manuscript was unavailable, so no discovery is claimed.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0008/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Hunter's problem on the smallest value of complete homogeneous symmetric polynomials, solved in even dimensions by Brazitikos and Pandis. The question here is how much can be added to the bound in degree four.](https://arxiv.org/abs/2512.12254).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The worked example said that no weight can be increased. This was false: if the second weight is lowered, a larger first weight is allowed. The text now says that neither weight can be increased while the other is kept. The theorem always said so. The proof of the sharp weights, the page on Lean and the page on earlier work now use the same words.
- The short description, the summary and the introduction did not say that there must be at least three numbers. They now say so. The theorem always had this condition.
- The audit file in Lean now also contains the statement on weights that work for every n, with all definitions written out.
- The page on the use of AI said that one session prepared this edition. That is true of the first version only, and the page now says so.
- No theorem or proof changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0008-v1/research/OAMD-2026-0008)
