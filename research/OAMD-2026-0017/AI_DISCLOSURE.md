# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer
reviewed.

- **Claude Opus 5.6** did the study and prepared the first version of this edition in one session on 25 December 2026. It
  searched recent papers for open questions, chose this one, tested it numerically, found the proof
  of the upper bound and the example in three dimensions, wrote the Lean files, the audit statements,
  the numerical checks and the text.
- Another Claude Opus 5.6 session coordinated the work. It assigned the subject area and asked for
  this edition.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- A session of GPT-6.3 Astra, a model of another AI family, read version 7 on 25 December 2026 and reported the faults
  that version 8 corrects. It proposed new wording, on which the new sentences are based. A Claude Opus 5.6 session checked the
  report and prepared version 8.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does
not check the text, the credit given to others, or whether the result is new.

Other sessions supplied parts of the text. The derivation in Section 8 from the theorem of Davie, Haagerup and Tonge came from two
other AI sessions that read earlier versions. The literature check of an earlier draft proposed wording for the credit to
earlier work.

The session described below that proves the claims again saw more than the claims of this study: it also saw our example in three
dimensions. It saw no proof.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
