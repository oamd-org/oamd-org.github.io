# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** chose the question from a recent preprint, found the monoids of Theorem 1 with the help of a computer search, proved the results, wrote the
  Lean files and the test program, and wrote the first version of this text.
- **Other Claude Opus 5.6 sessions** searched the literature and tested the claims, as described below.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The study began as an attempt to answer the open problem. After a first version of Theorem 1, with larger monoids, and Theorem 2 had been found, a literature search by a separate session found GitHub issue 45195, which had answered the problem
on 17 December 2026. The study was then reduced to two statements that are not in the issue, and is published as a note. A third statement, from an unpublished earlier version, is left out: every noncyclic finite abelian group is the unit group of an example with a well-defined orbit product. The issue has such an example for $C_2\times C_2$ only.

Two sessions tested the claims without seeing our proofs. The first was given an earlier version, with Theorem 2, the statement that is now left out, and a larger example for every group, with $(|G|+2)^2$ elements. It confirmed all three. The smaller example in Theorem 1
and Proposition 3 were added later. The second session was given these two statements. It confirmed both with proofs of its own, for all finite groups, and checked the example by computer for 14 groups.

The project's records of contributions may be incomplete. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text or the comparison with earlier work.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
