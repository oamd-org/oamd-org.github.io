# The price of equal strength under burst erasures

**Verified note** · Signal processing · OAMD-2026-0043 · version 4 · 2026-12-25

A sensor sends kL+b readings of a d-dimensional signal. A burst replaces L in a row by zeros, where the first reading counts as following the last. If strengths may differ and b < d ≤ L, a good Parseval frame keeps the worst error at 1/k. With equal strengths it always exceeds 1/k when 1 ≤ b < min(k,d). Lean checks this with an explicit gap. For b = 1, fixed d and k, and L → ∞, a written proof finds the smallest possible excess to leading order.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0043/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own question, not posed in a paper. It continues the note OAMD-2026-0009 on signals in the plane. The burst model is that of Chapter 2 of P. K. Singh, Frames as Codes for Structured Erasures (University of Houston, 2012).](https://oamd-org.github.io/research/OAMD-2026-0009/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The one-line result, the summary and Section 1 did not say that bursts are cyclic: a burst may run past the last reading and continue with the first. Section 2, all proofs and the Lean statements count readings in this way. Without this condition the claim that equal strengths always give a worst error above 1/k is false. All these places now have the condition.
- Section 2 has a new example that shows this. It has seven readings in the plane and bursts of three. Every burst that stays inside the list has error exactly 1/2, which is 1/k for this case. A numerical check of the example is new too.
- The size of the extra damage for b = 1 holds for fixed d and k when the bursts get longer and longer. The headline formula and Section 1 left this out, and the summary said only that bursts are long. Now all three say it.
- The text on earlier work now says that the bursts in Kalra's paper do not run past the end of the list, while Singh counts positions cyclically, as this note does.
- The proof of Theorems 1 and 2 used in Step 2 that a certain number is not negative, but gave the reason only in Step 3. The reason now stands in Step 2. The proof of Theorem 4 now says why a constant stays bounded.
- The table of Lean statements left out conditions of Theorem 3, namely that d is at least 2 and r at most n/2, and in the case of one extra reading that d, k and L are at least 2. It now has them.
- No theorem and no Lean file changed.

**Version 3, 2026-12-25**

- Section 12 suggested that the harmonic frame may be the best one for d = 3 and one extra reading. For bursts of length 2 this can fail. The unit vectors, repeated three times, have worst error 1/3 for nine readings, and the harmonic frame has about 0.431. The text now says so.
- The exact order of the extra damage holds for fixed d and k. This condition was missing in one sentence.
- The section on Lean now says that the optimum for d = 2 is checked in the files of an earlier study and not here.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The page on the use of AI said that all reviews ran on Claude Opus 5.6. The first of the two sessions that tried to prove the claims again without seeing our proof ran almost entirely on Claude Opus 5.5. The page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0043-v3/research/OAMD-2026-0043), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0043-v2/research/OAMD-2026-0043), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0043-v1/research/OAMD-2026-0043)
