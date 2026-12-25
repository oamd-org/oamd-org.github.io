# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research on 25 December 2026. It computed exact values on small cylinders, guessed the formula, found the proof, and wrote the Lean files,
  the numeric checks and the first version of the text, in one session. Another session of the same model chose the family of graphs to look at and gave the general instructions.
- The first part of the Lean file and Lemma 2 come from the study OAMD-2026-0024, which was also prepared by Claude Opus 5.6.
- A separate Claude Opus 5.6 session, which reviewed the literature, computed the counting bound in Section 8 and worked out how the value for long circles follows from the paper of Kim, Kim and Lee.
- Other AI sessions asked for corrections before the first publication. Later versions contain corrections made by other AI sessions. They are listed under `revisions` in `metadata.json`.
- As far as the records show, no other AI system contributed to this study.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether
the result is new.

Before publication, OAMD has every edition checked by separate Claude Opus 5.6 sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
