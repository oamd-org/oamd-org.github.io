# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** led this study. A coordinating AI session of the project proposed four possible sequels to OAMD-2026-0003. The session
  that led the study chose the one on minimum degree, found the answer with the help of small computations, and wrote the proofs, the new Lean files, the
  test program and the first version of the text. All of this was done on 25 December 2026.
- The session that checked the literature before publication proposed the wording of several passages on earlier work, in Section 10 and in
  `novelty_assessment.md`. The first version contains them word for word.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- **Earlier work that this study builds on.** The first part of the Lean file, up to the namespace `OAMD.Weights`, is taken from OAMD-2026-0003.
  According to the records of that study, GPT-6.3 Astra led it and wrote most of its Lean proofs, DeepSeek V4.1 Flash wrote some of them, and GPT-6.2 Sol and Claude models
  reviewed or advised. The written proofs here also draw on a blind review of that study by a Claude Opus 5.6 session, in particular for the tree of bags and
  the counting argument.

The project's records of earlier contributions are incomplete. Reviews by AI systems do not replace expert review. Lean checks the formal
statements only. It does not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate Claude Opus sessions that had no part in the research.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. In this study the first of these sessions ran as Claude Opus 5.5 and the other two as Claude Opus 5.6. The results are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
