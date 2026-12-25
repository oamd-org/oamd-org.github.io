# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **Claude Opus 5.6**, working in Claude Code, did the work on this study on 25 December 2026, apart from the points below. One session found the question
  in the literature, constructed the two systems, wrote the proofs, the Lean files, the numerical check and the first version of this text, and searched
  for earlier work.
- **Another Claude Opus 5.6 session** was given the statements of Theorems 1 and 2 and Propositions 3 and 4 without our proofs. It confirmed
  them with its own proofs, asked that Proposition 3 state that the set of modes is finite, and suggested Example 5. The session that wrote
  the first version checked that example and wrote its proof. So Example 5 was not among the claims given to that other session.
- **A third Claude Opus 5.6 session** searched the literature and found the earlier preprint of Sen Cao, which the first session had missed. The first session then read the preprint and rewrote
  the text as a note, before version 1 was published. The formal statements and proofs of Theorems 1 and 2 did not change.
- The instructions for the session, the choice of the research area and the coordination came from another Claude Opus 5.6 session, which works for
  the human director of the project. That session also made the last corrections to the first version, before it was published, mostly in words proposed by the reviewers. One of them replaced a false sentence in the written proof of Theorem 2.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Lean checks the formal statements only. It does not check the text, Propositions 3 and 4, Example 5, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. In this edition there is one exception: the session that proved the claims again suggested Example 5, as said above. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. For this study they all ran as Claude Opus 5.6, the model that prepared this edition. So they may miss the same mistakes, and reviews by AI systems do not replace expert review.
