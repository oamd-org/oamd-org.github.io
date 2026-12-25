# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. It found the conjecture in the source, solved a
  discrete version of the problem numerically, found the threshold and the exact value, wrote both proofs, the Lean files, the numerical checks and the text, and
  searched the literature.
- Another AI session coordinated the work. It assigned the subject area, asked for a Lean proof of the strict inequality, and asked for this edition.
- While this edition was being written, AI sessions that had not taken part in the research sent corrections of wording for the written proof, and reports on three
  of the cited papers. Two short arguments also came from them: the remark "Other distances" in Section 7 from the maths reviewer, and the lower bound from the
  special case in Section 9 from the literature reviewer. These are included.
- After this text was written, a further AI session looked for general theorems that imply our results. It found the short proof of Theorem 1 from the duality theorem that is now in Section 9. The research session had already used this argument for the disproof in its draft, and had then replaced it by the cycle.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Contributor records may be incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new. That eCor is not larger than the value in Theorem 2 has a written proof only.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are closely related to the one that prepared this edition, and reviews by AI systems do not replace expert review.
