# Alpha-convex functions with a gap: when every expression occurs

**Verified note** · Complex analysis · OAMD-2026-0098 · version 2 · 2026-12-25

Alpha-convex functions are defined by an expression that must have positive real part on the unit disk. In 2018 Kazantsev asked which such expressions occur. Our study OAMD-2026-0029 showed that all occur exactly when α ≤ −2 or α ≥ 0. This note extends that result: all expressions 1+O(z^p) occur exactly when α ≤ −2/p or α ≥ 0. Between −2/p and −2/(p+1), a small first coefficient is enough and a large one is impossible. The proof is a short application of a known lemma.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0098/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. V. Kazantsev, On some “collateral” effects in the alpha-convex theory, Lobachevskii J. Math. 39 (2018), Open problem, p. 1367](https://doi.org/10.1134/S199508021809041X).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- For p = 2, Theorem B (a) follows at once from Proposition 1 and a formula in the paper of Kazantsev that the study already cites. The text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0098-v1/research/OAMD-2026-0098)
