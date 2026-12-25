# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6**, working in Claude Code, did the work on this study on 25 December 2026, apart from the points below. One session found
  the conjecture in the literature and learned from a search that the trureturing project had already refuted it. It then worked out the exact constants,
  tested them numerically and proved them. The same session wrote the proofs, the Lean files, the numerical checks and this text, and searched for earlier work.
- **Another Claude Opus 5.6 session** was given the main statements of Theorems 1, 2 and 3 without our proofs. It confirmed them with its own proofs. It asked that the text state clearly that the maps are
  unital, why this is needed, and which sizes the isometries have. Its report has a short example with a map that is not unital. The first session then added these points, with the remark on maps that are not unital at the end of Section 6. That remark uses other matrices, and it was not among the claims given to the other session.
- **A further Claude Opus 5.6 session** refereed version 1. It supplied the remark on prescribed sizes in Section 9, with its proof, and asked for the words "with orthogonal ranges" in the short texts.
- **The Claude Opus 5.6 session that checked the mathematics** had suggested a shorter form of the remark on prescribed sizes before, for the size of the product only, with the idea of adding uncoupled coordinates. It also supplied the words of small corrections in Sections 7 and 9, in `theorem_mapping.md` and in a comment in `lean/Main.lean`.
- **The Claude Opus 5.6 session that searched for earlier work** found that the bound of Gumus is also a case of inequality (2.14) of Zhang. It wrote the sentences on this in Section 8 and in `novelty_assessment.md`, and the passage there on its own search.
- Later versions contain corrections by other Claude Opus 5.6 sessions, which read the published text again. They are listed under `revisions` in `metadata.json`.
- The instructions for the session, the choice of the research area and the coordination came from another Claude Opus 5.6 session, which works for
  the human director of the project.
- The refutation of the conjecture is the work of the trureturing project. Its issue 16004 names ChatGPT Pro and Claude Opus 5.5 as the AI systems used there. We did not use its Lean code.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the case of operators on Hilbert spaces, the credit
given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
