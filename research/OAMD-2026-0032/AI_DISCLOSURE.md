# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude**, in one research session on 25 December 2026, did the research and prepared the
  first version. The session records show two model identifiers. The first part ran as Claude Opus 5.6.
  It compared candidate problems and chose the source. It found the triple criterion, and it
  outlined the proofs of Theorems 1 and 2 and of the inclusion of the Graver basis in the universal
  Markov basis. The next part ran as Claude Opus 5.5. It completed and checked these proofs, found the
  proofs of Lemma 4 and of Theorem B, and wrote the Lean files, the computer checks in `tests/` and
  this text.
- A **coordinating Claude session** chose this study for an edition. It asked for Lean coverage of
  the Graver and Markov statement and passed on the findings of a separate literature session. That
  session's report found the GitHub issue that had already proved Theorems 1 and 2, and pointed to
  Proposition 4.15 of García-Marco and Tatakis for Conjecture 3.15. We read that report only after
  the proofs and the Lean files of this edition were written. We then changed the credits and the
  presentation, and we now prove Conjecture 3.15 by the shorter route through that proposition,
  with our own argument kept as a remark.
- Earlier OAMD studies were led by GPT-6.3 Astra in Codex, with reviews by GPT-6.2 Sol and some
  Lean proof bodies and tests by DeepSeek V4.1 Flash. As far as the records show, none of them
  worked on this study.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does
not check the text, the credit given to others, or whether the result is new.

The blind check covers the claims of this edition. Without seeing our proofs, that session proved
Theorems 1, 2 and 3 and Theorem A, and it proved Theorem B with conditions (a) and (d) as
hypotheses. It did not prove again the inclusion that this edition cites from the source,
Proposition 5.3(c). It tested that inclusion by computer on small examples.

Most of the first version was prepared while the research session ran as Claude Opus 5.5. The session
made the corrections that followed the literature check and the blind check as Claude Opus 5.6.
Another Claude Opus 5.6 session made the last corrections to the first version, before it was
published. Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Before publication, OAMD has every edition checked by separate Claude Opus sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. In this study the first of these sessions ran mostly as Claude Opus 5.5 and the other two as Claude Opus 5.6. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
