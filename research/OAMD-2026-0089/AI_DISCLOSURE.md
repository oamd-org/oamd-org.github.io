# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.5 and Claude Opus 5.6** did the research and prepared the first version in one session on
  25 December 2026. The session ran mostly as Claude Opus 5.5 and partly as Claude Opus 5.6. It chose the
  question from a list of candidates, noticed that the printed question fails for a trivial reason, found
  a proof of the corrected statement, wrote it out first for one digit sum and then for all iterates, wrote the Lean
  files, the numerical checks and the text, and searched the literature.
- Two of the reviewing sessions described below also wrote text that is in the first version: most of Section 6 on earlier
  work, with parts of `novelty_assessment.md`, and a few sentences in Sections 3 and 7.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Contributor records may be incomplete. Lean checks the formal statements only. It does not check the text,
the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the ones that prepared this edition, and reviews by AI systems do not replace expert review.
