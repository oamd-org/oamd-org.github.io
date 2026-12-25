# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** chose the question from a recent thesis, found the examples and the proofs, wrote the Lean files and the test program, and wrote this text.
- **Other Claude Opus 5.6 sessions** test the claims and search the literature, as described below.

The session that tested the claims without seeing our proofs was given Theorems 1, 2 and 3 and Corollary 7.15 of the thesis. It proved the three theorems in its own way, found the same gap in the thesis, and also looked at infinite dimension, closure and fixed dimension. It was not given Corollary 4, the statement on three real dimensions, or the inequality with the error term $10\sqrt\varepsilon$ in Section 8.

The negative answer to the question of Galvão and Brod in Section 8 was found independently, but others had published it earlier. The text says so.

After version 1 was published, other Claude Opus 5.6 sessions found that Theorem 2 follows from published results in a few lines. The text now gives the derivation.

The project's records of contributions may be incomplete. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text or the comparison with earlier work.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
