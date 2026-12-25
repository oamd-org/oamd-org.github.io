# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer
reviewed.

- **A Claude Opus 5.6 session that had reviewed study OAMD-2026-0035** asked how its result extends to edges of at most r vertices. It proved a general count (n ≥ 2r(r−1)) and gave a first
  version of the examples, for r = p² + p + 2 with p prime, from planes with a subplane. The example with ten vertices in Section 6 is also from its report.
- **Another Claude Opus 5.6 session** did this study on 25 December 2026. It checked that proof, found the present examples of Theorem 2 and Theorem 3 (b), wrote the Lean proofs, the audit statements, the program and the text, and searched the literature.
- **The session that checked the claims without seeing our proof** also found and proved the sharper count that is now Theorem 1, and showed that it is exact for r = 3. The Lean proof of it was
  written afterwards by the session that did the study.
- **The session that reviewed the mathematics** found Theorem 3 (a) and pointed out that Construction 31 of the source already gives the order r². Several remarks in Section 7 also come from its report. It also supplied words in Section 2 (on Construction 31 and on smaller n) and most of the two paragraphs below on the blind check and on independence.
- **The session that checked the citations** proposed the credit to the work on coverings and, in Section 7, the bound (r−1)² + 1 for the case that all pairs are adjacent.
- **Later versions** contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The blind check was first given Theorem 1 in the weaker form, Theorem 2, Theorem 3 (b) and Corollary 4 (a) to (c) with the weaker upper bound. Later it was given Theorem 3 (a), the examples for even q in Section 7 and the values N₀(3) = 10 and N₁(3) = 9, again without proofs. It confirmed all of these.

Two checks were not independent. The proof in Section 4 is the blind session's own. It was checked by the session that did the study, by the session that reviewed the mathematics, and in Lean. Theorem 3 (a) and two remarks in Section 7 (edges of size exactly r, even q) come from the session that reviewed the mathematics. Theorem 3 (a) was checked by the blind session and in Lean, and the examples for even q by the blind session. The remark on edges of size exactly r was checked only by the session that did the study and the one that proposed it. The bound (r−1)² + 1 was checked by the session that reviewed the mathematics. The remaining remarks in Section 7 were checked by the session that reviewed the mathematics. They had no blind check and are not in Lean.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not
check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. In this study all three also contributed results or remarks, as described above. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
