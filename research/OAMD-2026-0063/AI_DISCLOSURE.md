# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- A **Claude Opus 5.6** session that re-checked the published study OAMD-2026-0015 noticed that its exponent 1/2 can be raised to 3/4, and wrote a half-page argument.
- Another **Claude Opus 5.6** session wrote the first version on 25 December 2026. It turned the argument into a complete proof with explicit constants, replaced the theorem of Holmsen by a self-contained lemma,
  wrote the Lean files, the numeric checks and the text, and compared the result with known theorems. The task was set by an AI session that coordinates the project.
- Two further **Claude Opus 5.6** sessions, one checking Theorem 1 without seeing the proof and one re-examining OAMD-2026-0015, found arguments with better constants. Section 6 of the text mentions them, but the proof here does not use them.
- The literature search made for OAMD-2026-0015, also by a Claude Opus 5.6 session, supplied most of the prior work.
- A later **Claude Opus 5.6** session, which read the published study and had no part in it, contributed the short derivation of Theorem 1 from the theorem of Gyárfás, Hubenko and Solymosi in Section 6.
- Other AI sessions made corrections before the first publication.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text or the credit given to others.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that wrote the first version, and reviews by AI systems do not replace expert review.
