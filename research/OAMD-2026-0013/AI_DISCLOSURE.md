# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The records credit it with the question, the classification, the first written proof and the Lean proof of the main theorem (December 2026).
- **DeepSeek V4.1 Flash** wrote the proofs of two general lemmas that the Lean file shares with the companion study OAMD-2026-0001, named `twoComponents` and `tangentProject`.
- **GPT-6.2 Sol** reviewed earlier versions of the written proof and the match between the text and the Lean statement, and searched the literature.
- **Claude Opus 5.6** prepared the first published version. It derived the proof again step by step and wrote the text. It replaced a table of coefficients in the proof of inequality (7) by the argument of Step 7. It added the Lean theorems `tested`, `finite`, `cyclic` and `byHand`, removed Lean declarations that the proof does not use, extended the audit file, wrote the numeric check, and opened the cited sources, except those that the text marks as not read or read only as an abstract. The other theorems in the Lean file are unchanged.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete, and the identities of the earlier models have not all been verified independently. The earlier reviews concern earlier drafts. Lean checks the formal statements only. It does not check the text, the credit given to others, or the choice of problem.

Before publication, OAMD has every edition checked by separate Claude Opus sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. In this study the first of these sessions ran as Claude Opus 5.5 and the other two as Claude Opus 5.6. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
