# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. The question for even m came from another session of the same model, which had just finished the study OAMD-2026-0039. This session computed
  the best lotteries for all tournaments with 4, 5, 6 and 8 candidates by linear programs, found the elections that give the lower bound and the formula L(m), found the argument with one ballot and half of the worst cases,
  proved the strict upper bound, wrote the programs for eight and ten candidates, the Lean files, the checks and the text, and searched the literature.
- The proof of the key lemma in Section 7.1, its Lean version and the Lean proof for odd m were taken over from OAMD-2026-0039, which was prepared by another session of Claude Opus 5.6.
- The first draft did not describe the lower bounds of Frank and Lederer for even m correctly, because it relied on the short summary in the source. This edition was corrected after their paper had been opened.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- The source, arXiv:2612.20914v1, reports its own use of AI systems.

Contributor records may be incomplete. Lean checks the formal statements only. It does not check the programs for eight and ten candidates, the written proof of Section 9, the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are closely related to the one that prepared this edition, and reviews by AI systems do not replace expert review.
