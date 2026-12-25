# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** found the conjecture while reading papers on inequalities for means, found the proof, wrote the Lean files, the
  numerical checks and most of the first version of this text, and searched for earlier work. This was done in one session on 25 December 2026.
- The session that searched the literature, described below, supplied the direct argument for homogeneous means at the end of Section 6 and some sentences in `novelty_assessment.md`. The session that checked the proofs and the session that prepared the study for publication supplied a few short changes of wording and the title.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. These corrections added the two examples in Section 9 (version 2) and the argument there that every ε in I works (version 4).

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

The blind check described below covers Theorem 1 and Corollary 2. It does not cover Corollary 3, the direct argument at the end of Section 6, or the examples and the argument in Section 9.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. In this edition there is one exception: the literature session proposed the direct argument at the end of Section 6, as said above. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
