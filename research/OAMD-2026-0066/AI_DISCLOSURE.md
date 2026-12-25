# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. It read the limits sections of earlier studies in this
  collection, chose the case p = 1 of OAMD-2026-0034, tested a formula numerically, found the proof, and wrote the Lean files, the audit statements, the
  numerical checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for this edition.
- The session that searched for earlier work, also Claude Opus 5.6, found the paper of Linhart before the first version was published. It wrote the first form of the paragraph on Linhart's conjecture in Section 4 and of the comparison with Linhart and with Cohn and Kumar in Section 8 and in `novelty_assessment.md`. The argument that the theorem of Cohn and Kumar covers segments of equal length is from this session.
- The session that checked the proofs, then on Claude Opus 5.5, supplied the rule for the choice in Step 1 of Section 5, which closed a gap in the proof of (b).
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The blind check started from the first write-up, before the section on polygons and the comparison with U(ℓ∞ⁿ) were put into their present form. It may not cover them.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether
the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
