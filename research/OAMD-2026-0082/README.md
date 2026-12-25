# Hermitian Toeplitz determinants of convex functions, for matrices of every size

**Verified note** · Complex analysis · OAMD-2026-0082 · version 4 · 2026-12-25

Let f(z) = z + a₂z² + … map the unit disk one-to-one onto a convex region. A 2020 conjecture says that a determinant built from 1, a₂, …, a_q lies between 0 and 1. Papers settled it for q ≤ 4. This note proves it for every q, quickly from known theorems, and claims no discovery. We found no earlier proof for all q. Sharp lower bounds for convex functions of order α ≥ 0 and starlike functions of order α ≥ 1/2 have a written proof only.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0082/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Cudna, Kwon, Lecko, Sim and Śmiarowska (2020), quoted as Conjecture 1.1 by Sun, Wang and Tang, J. Math. Inequal. 17 (2023), p. 987. We could not open the 2020 paper.](https://doi.org/10.7153/jmi-2023-17-63).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “This session derived every step again, compared the Lean statements with its own version and tested the lower bounds on 1086 functions with exact arithmetic.” That was wrong or not exact. It now says: “This session derived every step again, compared the Lean statements with the text, and the bounds also with its own Lean version, and tested the lower bounds on 1086 functions with exact arithmetic.”
- The page on the reviews said about the review of earlier work: “It found that one step, a formula for the coefficients, follows from a theorem of 1973, and that the whole proof combines known theorems.” That was wrong or not exact. It now says: “It found that one step, a formula for the coefficients, follows from a theorem of 1973, and that the proofs combine known theorems, apart from a short argument on the cases of equality that it did not find elsewhere.” It also said: “The paper of 1973 could not be opened.” That was not exact either. It now says: “The session did not read the paper of 1973 itself.”
- The page on AI systems said that one session prepared this edition. That session prepared the first version, and the page now says so.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied passages and a credit that are now in the study. The page now names them.
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now says that all later versions contain corrections, not only those that it named.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The first sentence of the short summary was false. It left out that the function must be normalised, that is f(0) = 0 and f′(0) = 1. Without this condition f(z) = 2z is a counterexample. The summary, the one-line text and the short formula now state the condition. The theorems always had it.
- The short texts now say for which orders α the sharp lower bounds are proved: α ≥ 0 for convex functions and α ≥ 1/2 for starlike functions. The section on limits also names the convex case.
- The proof of Theorem 3 (a) now says why its first part also settles the two end cases, α = 1/2 for starlike and α = 0 for convex functions.
- The list of what Lean checks now names both audit theorems behind Theorem 1. The text says that the bounds for convex functions also use the theorem of Marx and Strohhäcker.
- No theorem and no Lean file changed.

**Version 2, 2026-12-25**

- The summary said that earlier papers had settled the orders up to 4 one at a time. One paper treats two orders together. The words are gone.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0082-v3/research/OAMD-2026-0082), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0082-v2/research/OAMD-2026-0082), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0082-v1/research/OAMD-2026-0082)
