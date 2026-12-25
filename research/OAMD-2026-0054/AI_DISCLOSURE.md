# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. It searched for open
  questions about best constants, found the two questions, tested them numerically, found the proof and the example,
  wrote the Lean files, the audit statements, the numerical checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for this edition.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the
credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review. Not every check was independent. The short argument in Section 7 was added in version 3, and checking sessions found it. One found it for exponents up to 3/4. The session that checks the proofs extended it to 5/6. The session that checks the literature found its exact end.
