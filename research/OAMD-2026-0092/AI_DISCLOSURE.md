# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. It chose the question, found the examples, wrote the proofs, the Lean files, the audit statements, the exact checks and most of the text, and searched
  the literature.
- Another Claude session coordinated the work and asked for this edition. A third one, which searched the literature, found that both questions had been answered earlier, in part or in general. The study was then changed and extended.
- A fourth one, which proved the claims again from their statements, pointed out that Theorem 1(b) needs a lower bound on ρ. The remark at the end of Section 4 follows this up.
- The session that searched the literature also wrote the sentences on the paper of Reams that are in the first version, in Sections 5 and 7 and in `novelty_assessment.md`. The session that checked the mathematics proposed a few short changes of wording in Sections 2, 3, 5 and 6 and one line of `theorem_mapping.md`, which are also in the first version.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- The earlier refutations and answers are the work of others. They are cited in the paper.

The blind check was given Theorems 1 to 4, without the last sentence of Theorem 4 and without the six-cycle in Theorem 3(b), an example from earlier work. It was not given the remark at the end of Section 4 or the statement that 4 is the least order. Theorem 1(b) and the endpoint t = 1/n were added to its task after the first report.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate Claude sessions (Claude Opus 5.6 and Claude Opus 5.5) that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
