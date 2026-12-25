# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the investigation from which this study comes. The project notes of 21 December 2026 contain the factor for every number of terms, a proof that the
  maximum is taken once, and the expansion for long sums.
- **GPT-6.2 Sol** reviewed the written arguments of that investigation.
- **Claude Opus 5.6** prepared the first version of this edition. One session, which read the published study OAMD-2026-0011 again, noticed the factor 4/3 for two terms. The session that wrote the first version worked out the
  general factor and compared it with the notes of 21 December. It completed the description of equality, found the identity for two terms, wrote the Lean proof, the tests and
  the text, and searched for earlier work.
- A separate session, which ran mostly on Claude Opus 5.5, checked a first written version of the proof and proposed corrections to its wording, which are included here. The same session later checked the proofs of this edition line by line.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. The review by GPT-6.2 Sol concerns the notes and does not cover the Lean file or this text. Lean checks the formal statements only. It does not
check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that did not do the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
