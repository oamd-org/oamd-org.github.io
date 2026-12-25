# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6**, working on 25 December 2026, searched recent papers on difference equations for open questions, chose this one, found the formula for V₃ by computer experiments, and proved the theorem. It wrote the Lean files, partly
  with a program that generates cases, and the numeric checks. After the proof was finished it found the title of the removed record of Zixuan He and short extracts from it. The same system then wrote the first version of this text as a note without a claim of discovery.
- A separate Claude Opus 5.6 session, which was given only the claims and proved them again, supplied the start (90, 100, 40, 0) that shows why eleven blocks are needed, the precise form of the statement that there is no independent fourth integral on R, and the remark on continuous maps onto a cube.
  These points were then added to the text, and the first two to the Lean files, by the session that wrote the first version.
- A separate Claude Opus 5.6 session checked the literature. It found the abstract of He's record in DataCite and the earlier Lean formalisation by Google DeepMind, and proposed the wording of the credit.
- Another AI session coordinated the project, asked for this edition and gave instructions on credit and wording. It is not recorded as having contributed to the mathematics.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. In this edition all three are exceptions: the session that proved the claims again supplied the points named above, the session that checked the literature supplied the start (5, 3, 2, 4) in Section 3, which has the same three values as (5, 2, 1, 3) but lies on another orbit, and the session that checked the proofs supplied the sentence in Section 7 that says why the sum over eleven steps is a first integral. For this edition all of these sessions ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
