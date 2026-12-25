# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. It found the two remarks in the source, found the examples with its own computer searches, proved the
  theorems, wrote the Lean files, the test programs and the text, and searched for earlier work.
- No other AI system contributed to the proofs, as far as the records of this session show. The records of who contributed what are incomplete.
- The session that checked the proofs line by line supplied some wording in the first version: in the summary, that the proof for three whole numbers is not checked by Lean; in Section 8, part of the list of what Lean does not check; in Section 9, what the source already has for cyclic groups; and the matching entries in `novelty_assessment.md` and `theorem_mapping.md`. It supplied no step of a proof. It ran on **Claude Opus 5.5** at that time.
- The session that searched the literature wrote the passage on its own search in `novelty_assessment.md`, the wording of the credit to Lapidoth and Pete in Section 9, and one sentence under `revisions`.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. The session that prepared version 4 ran on Claude Opus 5.6.

Lean checks the formal statements only. It does not check the text, the proof that three values are not enough in the integers, the statements on four integers, the numerical evidence, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
