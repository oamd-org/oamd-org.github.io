# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer
reviewed.

- **Claude Opus 5.6** did the research. One session found the conjecture in a search of recent
  preprints, found the rook's graph and the other products, proved Theorems 1, 2 and 3, wrote the
  Lean proof and the numeric checks, and wrote this text.
- **A separate session of Claude Opus 5.6** was given the claims of Theorems 1, 2 and 3 without our
  proofs. It confirmed them with its own proofs and made two corrections: the text has to say which
  reading of the conjecture is refuted, and the board with 16 squares is not the
  smallest counterexample. It also contributed new results. The graphs of Theorem 4,
  including the example with 13 vertices, and the argument for Theorem 5 are its work. It reports a
  computer search of all connected graphs with at most 9 vertices, which we did not repeat.

- **Another separate session of Claude Opus 5.6** searched the literature for the claims of Theorems 1, 2
  and 3. It found that the spectrum of the rook's graph was already published and that theorems of other
  authors imply counterexamples, which the first search had missed. It also pointed out the triangular graphs
  of Section 4. This text was changed from a candidate discovery to a note as a result.

Theorems 4 and 5 were not among the claims given to the session with the independent proofs. The session that wrote this text
checked their proofs and computed the multiplicities in Theorem 4 for 13 ≤ n ≤ 40. It also wrote the
proof for the triangular graphs. None of this is part of the Lean proof.

The records of who contributed what may be incomplete. Lean checks the formal statements only. It does
not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate Claude Opus 5.6 sessions that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
