# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6**, working in Claude Code, did the study and prepared the first version on 25 December 2026. One session found the open problem in the literature and noticed that results of James and Mizuguchi answer it. It then found the bound
  of Theorem 1 and wrote the proofs, the Lean files, the numerical checks and most of the text. The same session searched for earlier work.
- The instructions for the session, the choice of the research area, the decision to publish the result as a note and the coordination came from another Claude Opus 5.6 session, which works for the human director of the project.
- Two of the reviewing sessions described below wrote a few passages of the first version. The session that searched the literature supplied the comparison with Maligranda's inequality in Section 7 and some sentences in `novelty_assessment.md`. The session that checked the proofs supplied a part of the list in Section 8 of what is only written.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the derivation of the answer from the literature, the credit given to others, or whether Theorem 1 is new.

The blind check described below covers Theorem 1 with its sharpness and Theorem 2 with the case of equality. Corollary 3 was not among the claims given to that session.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
