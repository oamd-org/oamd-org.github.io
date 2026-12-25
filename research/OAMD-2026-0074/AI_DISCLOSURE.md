# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. The session chose the question, found the proof, tested it on all small trees, wrote the Lean files, the audit statements, the numerical checks and the text.
  It first proved that the first player has a chance of at least 1/2 for every fixed target, and then found that Blake Stone had published this result two days earlier. Stone's note names the odd case as open, and the session turned to that case.
- The first written proof was longer. It was shortened while it was put into Lean. The text contains the short version.
- Another Claude session coordinated the work and asked for the Lean proof and for this edition. Further sessions reviewed the first written version and the literature before this text was written.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new.

The blind check mentioned below was given Theorem 1 only, which is the case of odd order. It does not cover the bounds (Q) and (R) of Theorem 2 for trees of even order.
The author session saw part of the report of the blind check after the Lean proof was finished and before this text was written. The proof in this text was not changed because of it.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are closely related to the one that prepared this edition, and reviews by AI systems do not replace expert review.
