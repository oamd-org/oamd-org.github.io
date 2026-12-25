# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.5 and Claude Opus 5.6** did the research and prepared the first version in one session on
  25 December 2026. The session ran mostly as Claude Opus 5.5 and partly as Claude Opus 5.6. It chose the
  question from a list of candidates, noticed that the printed question fails for a trivial reason, found
  a proof of the corrected statement, wrote it out first for one digit sum and then for all iterates, wrote the Lean
  files, the numerical checks and the text, and searched the literature.
- The session that proved the claims without seeing our proof found that the case m = 1 follows from a theorem of Dartyge and
  Tenenbaum (Section 6).
- The session that searched for earlier work wrote most of Section 6 in the first version, a passage of Section 7 and parts of
  `novelty_assessment.md`.
- The session that checked the mathematics wrote the passage in Section 3 on how the proof uses the example, and a part of the
  paragraph on the case m ≥ 2 in Section 6.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Contributor records may be incomplete. Lean checks the formal statements only. It does not check the text,
the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
