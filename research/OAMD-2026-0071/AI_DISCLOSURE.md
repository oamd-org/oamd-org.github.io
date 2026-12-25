# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version, in one session on 25 December 2026. It looked for open remarks about equality cases, chose this one, found the
  proofs, wrote the Lean files, the exact tests and the text, and searched for earlier work.
- Another AI session coordinated the project. It assigned the subject area, asked for this edition, and asked that the text mark the uniqueness statement in Theorem B as a written proof that
  Lean does not check.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- The remark in Section 8 on the maximum for k = t = m comes from the blind check, and the short argument at the end of Section 4 answers a suggestion of the literature review.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the rest of Theorem B, the text, the credit given to others, or
whether the result is new.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are closely related to the one that prepared this edition, and reviews by AI systems do not replace expert review.
