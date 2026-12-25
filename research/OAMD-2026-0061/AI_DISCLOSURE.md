# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. It took up two open points of the earlier study
  OAMD-2026-0021, found the functions and the proofs of Theorems 1 and 3 and of an earlier version of Theorem 2, searched for
  earlier work, and wrote the Lean files, the exact checks and the text. The certificate behind Theorem 3 comes from
  OAMD-2026-0021, which was also produced by Claude Opus 5.6.
- **A separate Claude Opus 5.6 session** was given only the claims, in order to check them. This session found the constant 73.0040… in
  Theorem 2 with its function, and proved it in its report. Our own constant had been 75.596…. We took over the function and the proof.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

**What the reviews found.** The separate session named above worked on an earlier version of the claims. It confirmed
that for every κ ≥ 9+4√5 one function fails from all starts at rest on a half-line, with a different function. It also confirmed the
earlier version of Theorem 2 with the constant 75.596…, and Theorem 3. It was not asked about starts on both sides, which Theorem 1 now
includes. A second session, which reviews the mathematics, reported that its own derivation and exact tests agree with the present
Theorems 1 and 2. It then read a nearly final version of this text line by line and found no fault in the three theorems. It then compared the
text with the Lean statements and found that they agree. A further session, which saw only the claim, confirmed Theorem 1 with starts on
both sides, with a function of its own. A literature session found the papers on border-collision bifurcations and on robust cycles that
the text now credits.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that
prepared this edition, and reviews by AI systems do not replace expert review.
