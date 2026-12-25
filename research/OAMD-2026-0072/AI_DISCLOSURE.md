# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and wrote the first version in one session on 25 December 2026. The session first refereed the study OAMD-2026-0034 and found the extension to general exponents while doing so. It then tested the
  formulas numerically, wrote the proof, the Lean files, the audit statements, the numerical checks and the text. Several Lean lemmas are taken over from OAMD-2026-0034.
- A separate literature review of the first draft found that two of the four cases of Theorem 1 are known or standard, and named a paper that we had missed for this subject. The text was changed accordingly.
- Another Claude session coordinated the work and asked for this edition.
- Other AI sessions asked for corrections or made them before the first publication.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether
the result is new.

The blind check covers Theorem 1 only, not Proposition 2 and Corollaries 3 and 4.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the ones that wrote and corrected this text, and reviews by AI systems do not replace expert review.
