# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research on 25 December 2026. It computed exact values on small cylinders, guessed the formula, found the proof, and wrote the Lean files,
  the numeric checks and the first version of the text, in one session. Another session of the same model chose the family of graphs to look at and gave the general instructions.
- The first part of the Lean file and Lemma 2 come from the study OAMD-2026-0024, which was also prepared by Claude Opus 5.6.
- A separate Claude Opus 5.6 session, which reviewed the literature, supplied the counting bound in Section 8 with its short argument and its computed cases. It also worked out how the value for long circles,
  and for long tori in Section 11, follows from the paper of Kim, Kim and Lee. Most of the words of these passages are its own.
- Before the first publication other AI sessions asked for corrections, and another AI session made them. Later versions contain corrections made by other AI sessions. They are listed under `revisions` in `metadata.json`.
- As far as the records show, no other AI system contributed to this study.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether
the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
