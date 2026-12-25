# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version, on 25 December 2026. It read the source, derived the differential equation, the bound in every
  degree and the shorter argument in degree six, found the counterexample to pattern (i), wrote the Lean files, the numerical programs and the text, and searched for earlier work.
- **Earlier work it builds on.** The study continues OAMD-2026-0005. The project records name **GPT-6.3 Astra**, working in Codex, as the lead of that study. The first sections of the Lean file, on complete
  homogeneous polynomials of a list and on critical points, are adapted from it. Other AI systems contributed to that study, and its own disclosure lists them.
- A separate AI session, which proved the statement of OAMD-2026-0005 again without seeing its proof, remarked that the middle value may occur more than once in degree six. That remark was the starting
  point of this study.
- Later versions contain corrections by other Claude Opus 5.6 sessions, which read the published text again. They are listed under `revisions` in `metadata.json`.
- The session that checked the literature also worded several sentences on earlier work, in Sections 1, 3 and 11 and in `novelty_assessment.md`. It supplied no mathematical argument.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
