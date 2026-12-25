# Alpha-convex functions with a gap: when every expression occurs

**Verified note** · Complex analysis · OAMD-2026-0098 · version 4 · 2026-12-25

Alpha-convex functions are defined by an expression that must have positive real part on the unit disk. In 2018 Kazantsev asked which such expressions occur. Our study OAMD-2026-0029 showed that all occur exactly when α ≤ −2 or α ≥ 0. This note extends that result: all expressions 1+O(z^p) occur exactly when α ≤ −2/p or α ≥ 0. Between −2/p and −2/(p+1), a small first coefficient is enough and a large one is impossible. The proof is a short application of a known lemma.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0098/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. V. Kazantsev, On some “collateral” effects in the alpha-convex theory, Lobachevskii J. Math. 39 (2018), Open problem, p. 1367](https://doi.org/10.1134/S199508021809041X).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the sessions that examined the study: “None of them wrote it.” That was wrong or not exact. It now says: “None of them wrote it, but each of them supplied something that is in the text. The session that reviewed earlier work supplied the description for α = −1, the direct argument for it and several passages on earlier work. The session that reviewed the mathematics supplied the example with |F′(0)| ≈ 0.541 and the statement on symmetric functions. The session that proved the claims without seeing our proof supplied the averaging argument for α = −1/n. The last two both proposed the sentence on α = −2/(p+1).”
- The page on the reviews said about the independent proof: “The remark on a second problem in the same paper was not in its list.” That was wrong or not exact. It now says: “Some smaller parts of the text were not in its list, among them the description for α = −1 and the remark on a second problem in the same paper.”
- The page on AI systems named only a part of what the sessions that checked the study had supplied, and its last paragraph said that they had no part in the research. The page now names what each of the three sessions supplied, and the page on the reviews refers to it.
- The page on AI systems named Claude Opus 5.5 as a second model of the reviews. Our records show only Claude Opus 5.6, the model that also prepared the study. The page now refers to the page on the reviews, which names the models.
- The page on AI systems said that only the corrections of version 3 came from another AI session. Those of version 2 did too. The page now says this of all later versions.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The summary of the text said that a small first coefficient is enough when the gap is one step too short. This was false for α = −1 and p = 1, where the coefficient must be 0. The summary now states the condition α < −2/(p+1), as Theorem B always did.
- A credit was missing. On page 1367 of the paper of 2018 Kazantsev proves that (1+z²)/(1−z²) does not occur for −1 < α < 0. This is part (c) of Theorem B for p = 1, and one direction of Theorem A for p = 2. The section on prior work and the page on earlier work now say so. The maximum in Theorem B (a) is contained in our study OAMD-2026-0027 for functions with the same gap, for every p. Both sections now say so.
- The section on prior work named only Lemma 2.4 of Ali, Nagpal and Ravichandran as the source of Lemma 2. For a first coefficient equal to 0 their Lemma 2.1 is needed. Both are named now.
- The second derivation for α ≤ −2/p, in the section on prior work, needs the condition h'(0) = 1. The text now states it.
- The page on the use of AI now says that another AI session made these corrections.
- No theorem, no step of the main proofs and no Lean file changed.

**Version 2, 2026-12-25**

- For p = 2, Theorem B (a) follows at once from Proposition 1 and a formula in the paper of Kazantsev that the study already cites. The text now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0098-v3/research/OAMD-2026-0098), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0098-v2/research/OAMD-2026-0098), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0098-v1/research/OAMD-2026-0098)
