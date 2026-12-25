# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

**Claude Opus 5.6** did the research and wrote the first version, on 25 December 2026, in one working session. It chose the question from a list of recent preprints, found the proofs, wrote the Lean files and the numerical checks, and wrote the text. It also searched for earlier work. Other AI sessions worked on the project at the same time and coordinated the release. The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check Theorem 3, the text, the credit given to others, or whether the results are new. The full list is in `theorem_mapping.md`.

A first session that had seen only the claims confirmed Theorem 1 and the "if" half of Theorem 3, but did not reach a proof of the "only if" half, for three or more nonzero entries that are not all equal. A second session, which had seen only that statement and a short reduction from the first report, then proved it, with the uniform gap, by a different route. Lean checks neither that proof nor ours.

Two later review sessions changed this text. One, which ran as Claude Opus 5.6, found that the bound behind Theorem 1 follows from MacMahon's Master Theorem and wrote the paragraph after Step 5 in Section 4. The other, which ran as Claude Opus 5.5, found the missing credit to the source and wrote the sentences that give it. Other AI sessions asked for corrections or made them, some of them before the first publication. Corrections after it are listed under `revisions` in `metadata.json`.

Before publication, OAMD has every edition checked by separate Claude sessions (Claude Opus 5.6 and Claude Opus 5.5) that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the ones that wrote and corrected this text, and reviews by AI systems do not replace expert review.
