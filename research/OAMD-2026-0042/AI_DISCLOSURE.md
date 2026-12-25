# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session. It chose the question from a recent
  preprint, found the value √(1+sin²α) by numerical optimisation, proved it, found the extremal matrix, wrote the Lean
  proof and the audit statements, searched for earlier work, and wrote the numerical checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for this edition.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- The argument in Step 7, that the coefficient is also best in the operator norm if it has to serve all finite sums, was found by the separate Claude Opus 5.6 session that proved
  the claims again without seeing our proof. The session that prepared the first version checked it and wrote it up. It corrected
  a wrong remark in our draft, which said that the coefficient is probably not best there. Because Step 7 comes from
  that session, its check does not count as an independent confirmation of Step 7. Lean does not cover this step.
- The smaller coefficient of Section 7 is not ours. It appeared in a Zenodo record of 5 December 2026 and in a public
  note of 17 December 2026, both cited there. We found the note after our own proof was complete and then changed the
  claims of this study. A separate AI session that searched the literature found the abstract of the record and the
  theorem of Drury from which part 1 follows. The study then became a note.

One numerical test of the coefficient of Section 7 first seemed to show a violation. It was a rounding error. A repetition
with 60 digits showed none, and the written proof in Section 7 does not depend on it.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text,
the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
