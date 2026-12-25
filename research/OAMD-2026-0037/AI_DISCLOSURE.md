# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** did the research and prepared the first version of this edition. It chose the conjecture, found the families, wrote the proofs, the Lean files and the test programs, and wrote the text of that version. It found the
  argument with scalar factors on its own. A later search showed that the GitHub user Javiops had published the same argument and a formal refutation three weeks earlier. For this reason the study is a note
  and not a candidate discovery.
- The entry by Javiops says that it was itself found and checked by AI agents.
- The session that reviews the mathematics proposed the wording of several passages on the earlier work of Javiops, in Sections 2, 10 and 12 and in `novelty_assessment.md`, and of a few other sentences. The first version uses this wording.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The project's records of contributions are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text, Theorem 3, or the
comparison with earlier work.

The blind check of this study was made on an earlier list of claims, which was Theorem 1. The session that made it also reached the largest size for n = 2 and the description up to scalars for n = 2, q ≠ 3 on its own. It does not cover Theorem 2 in general, the count of 256 families in Theorem 3, or Proposition 4.

Before publication, OAMD has every edition checked by separate Claude Opus sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. In this study the first of these sessions ran mostly as Claude Opus 5.5 and the other two as Claude Opus 5.6. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
