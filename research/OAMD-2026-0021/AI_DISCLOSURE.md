# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. It searched recent preprints for open questions,
  chose this one, rewrote the method as a recursion with a function of bounded slope, found by a numerical search that runs from
  rest can approach the three-point cycle, derived the explicit formula with the help of linear programming, and proved it. It also
  derived the certificate for convergence below the threshold with a computer algebra system, and wrote the Lean files, the exact
  checks and the text. The convergence half was known before.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

**Reviews known when this text was finished.** A separate Claude Opus 5.6 session was given only the claims. It proved both halves and
the equivalence again, end point included, with a different explicit run and a different argument for the convergence half. It also
pointed out that the source credits the convergence half to earlier work, and the text was made clearer on this point. That session
runs the same model that did the research, and reviews by AI systems do not replace expert review.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. For this study, a later session of the same model also
looked for known theorems behind the finished text. It found the argument in Section 8 that starts from the known cycles. Another session found the paper [9], an older source for these cycles. The results of the checks are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that
prepared this edition, and reviews by AI systems do not replace expert review.
