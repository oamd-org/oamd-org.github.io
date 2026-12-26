# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this note. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** found the list for five states and the proof of Theorem 3 while it was checking study OAMD-2026-0038. It wrote the Lean files, the test program and the text of the first version. Some general lemmas on positive semidefinite matrices in `lean/Main.lean` are taken from the Lean file of that study, which was also written by Claude Opus 5.6.
- **Other Claude sessions** test the claims and search the literature, as described below.
- The session that searched the literature supplied the remark on mutually unbiased bases and the credit to Ai, Huang and Zhang in Section 8, with the references [7] to [9]. In `novelty_assessment.md` it supplied the passage on the Zenodo record 24666499 and the statement that Zenodo removed the record 24666417.
- The session that reviewed the mathematics supplied the passage on finite dimension in Section 1 and the argument in the remark “How the boundary is read” in Section 6.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. The session that prepared version 3 ran on Claude Opus 5.6. Version 5 follows a reading of version 4 by a **GPT-6.3 Astra** session on 25 December 2026. That session found the two false sentences and proposed the new wording. A Claude Opus 5.6 session checked the findings and prepared version 5.

The session that tests the claims without seeing our proofs is given Theorems 1, 2 and 3, Lemma 4 and the statement that five is the smallest number of vertices. It is not given the inequality (1) or the remarks in Section 6. The remark that one mixed state is enough was added after that session had used such a family in its own proof.

Lean checks Theorems 1 and 2, the two consequences and the inequality (1), as listed in theorem_mapping.md. It does not check Theorem 3, Lemma 4, the text or the comparison with earlier work. The project's records of contributions may be incomplete.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
