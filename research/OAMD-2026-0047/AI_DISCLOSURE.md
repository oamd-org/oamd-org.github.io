# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6** found the question in the source, ran the exhaustive computations that suggested
  the answer, found and wrote the proofs, wrote the Lean files and the test programs, and wrote this text.
- **A second Claude Opus 5.6 session** searched the literature while the study was in progress. It found
  the earlier public answer about the maximum by Blake Stone and the earlier theorem on graphs in which every
  two vertices resolve. The study was then refocused on the minimum. That session also noted that the lower
  bound for odd orders carries over to the edge version. It worded several passages that give credit to earlier
  work, in Sections 6, 9 and 12 and in `novelty_assessment.md`.
- **A third Claude Opus 5.6 session** was given an earlier list of claims without the proofs. That list
  contained the claims about the maximum and the minimum for odd n in the vertex version. We were told that
  it confirmed them and also determined the minimiser for all even n in the vertex version, relying on
  exhaustive computation for n = 4 and n = 6. The session that wrote the first version had finished its own
  proof for even n before it was told, and has not read that report. The edge version (Theorem 2) and
  Theorem 3 were not among the claims given to the third session.
- **A later Claude Opus 5.6 session** asked whether a known theorem already implies the results. It found the covering argument of 2013 and
  supplied the shorter proof in Section 6.
- **A fourth Claude Opus 5.6 session** was given Theorems 2 and 3 without proofs, while the first version was being finished.
  It proved both in its own way. Its proof of Theorem 3 is different from ours and shorter. Our proof is
  the one printed here and checked in Lean.
- **The session that reviewed the mathematics** supplied the value of about 0.75n² for the variance of the
  graph G_9 (n = 1025) in Section 10, from its own simulation and numerical computation. The programs are
  not among the files of this study. It also corrected one sentence in the proof of Theorem 3 (Step 4 in
  Section 7). Both changes were made before the first version was published. In versions 2 and 3 it also
  worded single sentences in Sections 2, 8 and 9.
- Later versions contain corrections by other Claude Opus 5.6 sessions, which read the published text again. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. For this edition the literature check was made by the second session named above, so that check is not independent of the research. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
