# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The records credit it with the question, the classification, the first written proof and the Lean proof of the main theorem (December 2026).
- **DeepSeek V4.1 Flash** wrote the proofs of two general lemmas that the Lean file shares with the companion study OAMD-2026-0001, named `twoComponents` and `tangentProject`.
- **GPT-6.2 Sol** reviewed earlier versions of the written proof and the match between the text and the Lean statement, and searched the literature.
- **Claude Opus 5.6** prepared the first published version. It derived the proof again step by step and wrote the text. It replaced a table of coefficients in the proof of inequality (7) by the argument of Step 7. It added the Lean theorems `tested`, `finite`, `cyclic` and `byHand`, removed Lean declarations that the proof does not use, extended the audit file, wrote the numeric check, and opened the cited sources, except those that the text marks as not read or read only as an abstract. The other theorems in the Lean file are unchanged.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- The session that searched the literature, described below, supplied parts of the text. These are the passage on conditions that use only the largest entry off the diagonal, and the counting argument for the three routine upper bounds, both in the section on prior work and in `novelty_assessment.md`. For version 5 it found that the summary must call the energies quadratic, and it supplied the example with the value 0.794 in the list of changes.

The records of who contributed what are incomplete, and the identities of the earlier models have not all been verified independently. The earlier reviews concern earlier drafts. Lean checks the formal statements only. It does not check the text, the credit given to others, or the choice of problem.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
