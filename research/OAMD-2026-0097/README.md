# One trust-region step and one line search on a polytope: explicit two-sided bounds for the worst case

**Verified note** · Mathematical optimisation · OAMD-2026-0097 · version 4 · 2026-12-25

A sequel to our study OAMD-2026-0045 on a cheap method of Zhang and Xia for minimising a quadratic function: one trust-region step around the analytic centre, then one line search. That study treats m convex quadratic inequalities. Here we ask what happens on a polytope with m linear ones, where a larger ellipsoid fits. For m ≥ 3 the worst-case guarantee is at least the earlier bound for m−1 quadratic inequalities. Explicit examples show that this is right to leading order. The exact value stays open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0097/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Our own follow-up to OAMD-2026-0045: the same method for linear inequalities. The question for convex quadratic constraints is from Zhang and Xia, arXiv:2612.34341v1, Section 5.](https://oamd-org.github.io/research/OAMD-2026-0045/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- Section 8 and the page on the Lean proof list what Lean does not check. Both lists left out two statements of Section 1: that the centre is unique, and that the matrix H is positive definite. For these there is only the short argument in the text. The lists now name them. The Lean theorems hold for every centre and do not need them.
- The entry for version 3 did not name one change. Section 10 had said that we have no proof that Theorem 1 is never sharp. Since version 3 it says only that this text has no proof.
- The page on the AI systems named two models for the review sessions. The three review sessions that the page describes ran on Claude Opus 5.6, the same model that prepared this study. The page now says so.
- The same page said that the review sessions had no part in the research. There are exceptions: the session that checked the proofs supplied the present argument for the remark on redundant inequalities, and the session that searched the literature wrote the comparison with an older guarantee for polytopes in Sections 9 and 10. The page now names both there.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- Section 6 gave 0.301335 as the smallest quality that a numerical search found on a triangle. That search had stopped too early. A better one, now in the test program, reaches 0.301326 (rounded), and a second program with another method gives the same number. The sentence now gives this number. It is still not a proof that no smaller value occurs. No theorem depends on it.
- The summary now says that the lower bound holds for three or more inequalities, as Theorem 1 does.
- The text now says why the matrix in the method is positive definite, so that the region of step 2 is an ellipsoid. It used this without saying so.
- The page on the AI systems now says that later versions contain corrections by other AI sessions. No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The text said that the exact guarantee is not known for any number of inequalities. For two inequalities it is known, and it is 1. The sentence now starts at three.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0097-v3/research/OAMD-2026-0097), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0097-v2/research/OAMD-2026-0097), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0097-v1/research/OAMD-2026-0097)
