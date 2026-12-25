# The circular Dunkl–Williams constant of the complex ℓ₁ plane

**Candidate discovery** · Functional analysis · OAMD-2026-0017 · version 7 · 2026-12-25

In a complex normed space, take a circle of radius 1 whose centre has length 1, and shrink it to radius r. Its farthest distance from the origin keeps at least the fraction (1+r)/C, and the smallest such C is the circular Dunkl–Williams constant. It is 2 exactly for Hilbert spaces and never exceeds 9/4. Li, Zhao and Li asked for its value on complex pairs with norm |x₁|+|x₂|. We show that their lower bound √((71+17√17)/32), about 2.0998, is the exact value. For triples the constant is larger.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0017/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Li, Zhao and Li, arXiv:2612.38658v1, Section 7 (Open problems), first question, on the lower bound (11) of Theorem 5.1](https://arxiv.org/abs/2612.38658v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 7, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text.” That was wrong or not exact. It now says: “Versions 2 to 6: later reviews checked all changes, without running Lean, and passed the corrected text.”
- The page on the reviews said about the review of earlier work: “Four older papers could not be read.” That was wrong or not exact. It now says: “Several older papers were not read.”
- The page on the reviews said about the independent proof: “This session was given only the statements and the definitions, not our proof.” That was wrong or not exact. It now says: “This session saw the statements and our example in three dimensions, no proof.”
- No theorem, proof or Lean statement changed.

**Version 6, 2026-12-25**

- Section 7 and the page on Lean gave the impression that Lean states the bound 4 for the quotients in every complex normed space. The formal statement says only that the quotients are bounded above. The bound 4 is true, but it stands only inside the formal proof. The text now says so.
- Section 7 said that a small program checks the numerical values. This was false for three of them, namely 0.7808, 1.2578 and 2.2222. Version 3 had corrected this on the page on Lean only.
- Section 8 and the page on earlier work said that Step 3 of our proof follows from a theorem of Davie, Haagerup and Tonge. This was false. What follows from their theorem is the inequality that the proof takes from Step 3. The text now says so and shows how.
- Section 3 now says which pair of vectors it uses. It is the pair of Section 4 with d = 3/4.
- No theorem, proof or Lean file changed.

**Version 5, 2026-12-25**

- One step of the proof is also a short consequence of a known theorem. Davie, Haagerup and Tonge showed that the complex Grothendieck constant for 2×2 matrices is 1. The text now says so.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on Lean said that "we" compared the formal definition with the source. AI systems did this, and no human. The page now says so.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The line under the title of the paper asked how much the farthest distance can drop. The study answers another question: how far it can fall below what a Hilbert space guarantees. The summary was corrected in version 2, but this line was overlooked.
- The page on Lean said that the program checks all decimals. It does not check three of them, namely 1.2578, 0.7808 and 2.2222.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The summary and one sentence of Section 1 said that the constant measures how much the farthest distance can drop. They left out that the drop is compared with a factor that every Hilbert space guarantees. Without it the statement is wrong. The formulas were right.
- The page on earlier work now names a December 2026 result on a similar constant, so that the two are not confused.
- The page on Lean said that a comparison was made "by hand". An AI system made it by reading both texts.
- No theorem, proof or Lean file changed.

Earlier versions: [version 6](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v6/research/OAMD-2026-0017), [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v5/research/OAMD-2026-0017), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v4/research/OAMD-2026-0017), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v3/research/OAMD-2026-0017), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v2/research/OAMD-2026-0017), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0017-v1/research/OAMD-2026-0017)
