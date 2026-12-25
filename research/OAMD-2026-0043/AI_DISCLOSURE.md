# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the earlier work on this question. The records credit it with the
  statement and a written proof of Theorem 1 (22 December 2026), without an explicit gap and
  without a Lean proof.
- **Claude Opus 5.6** took part in that earlier work: a draft for two extra readings introduced the
  slack matrices, and a separate session checked an early version of the proof. For the first version of this edition it
  turned the proof into the explicit gap of Theorem 2, found and proved Theorems 3, 4 and 5, wrote the
  Lean proofs and the audit statements, ran the numerical searches, searched the literature and wrote the text.
- The Lean proof of the frequency estimate used in Theorem 3 is copied from the note OAMD-2026-0009.
  The records credit it to GPT-6.3 Astra.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements of
Theorems 1, 2 and 3 only. It does not check Theorems 4 and 5, the text, the credit given to
others, or whether the results are new.

The blind check described below took two sessions. The first confirmed Theorem 3, Theorems 1 and 2 for $b=1$, and
Theorem 4 for $d=2$ and for $k=2$. It could not prove the remaining cases of Theorems 1, 2 and 4, and Theorem 5 was
not among its claims. A second session was then given Theorems 1, 2, 4 and 5 without our proofs. Its brief said which
cases mattered most. It proved all four in full.

Before publication, OAMD has every edition checked by separate Claude Opus sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. In this study two sessions did the independent proof. The first of them ran almost entirely as Claude Opus 5.5, and all the others as Claude Opus 5.6. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
