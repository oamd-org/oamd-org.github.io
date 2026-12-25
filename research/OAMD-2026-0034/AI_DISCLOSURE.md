# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the study and prepared the first version in one session on 25 December 2026. It searched recent papers for open questions, chose this one,
  tested it numerically, found the proof, wrote the Lean files, the audit statements, the numerical checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for this edition.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The first write-up claimed three results. The literature check of that draft, and our own later search, found that one of them was already public and is not ours. The
literature check also traced another to earlier work and pointed out the printed remark discussed in Section 5. The text was changed accordingly: only Theorem 1 is claimed. After publication, a check by another AI session found that the main inequality of the proof is a case of a classical theorem. Since version 3 the study is a note. The blind check
started from the first write-up, before Section 5 was written, so it does not cover the calculation there.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether
the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
