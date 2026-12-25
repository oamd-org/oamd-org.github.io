# When is the Maclaurin inequality on the faces of a simplex an equality?

**Verified note** · Extremal combinatorics · OAMD-2026-0048 · version 2 · 2026-12-25

Put nonnegative numbers on all faces of one dimension of a simplex. In December 2026 Snellman proved a sharp bound for a sum of products of these numbers, a step that Sós and Straus had called easy in 1982. Equal numbers reach the bound. The paper shows that no others do when the faces are corners, and leaves the other dimensions open. We show that no others do in any dimension, and add a term that measures part of the loss. The proof is short and follows the paper's induction. The result can also be deduced from published entropy inequalities.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0048/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. Snellman, A Maclaurin inequality on the faces of a simplex, arXiv:2612.38604v1, Remark 7 (an unlabelled remark on the equality cases of Theorem 1)](https://arxiv.org/abs/2612.38604v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The text called the equality cases "new" for faces larger than single corners, although this study claims no discovery and the result also follows from published inequalities. It now says only what this study adds.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0048-v1/research/OAMD-2026-0048)
