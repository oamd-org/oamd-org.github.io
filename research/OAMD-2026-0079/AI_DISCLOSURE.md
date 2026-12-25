# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version, in one session on 25 December 2026. It found the numerical example in the
  PEPit library, repeated it with its own numerical search for up to four rounds, recognised the heights of regular simplices in the
  values, proved the formula, wrote the Lean files, the checks and most of the text, and searched for earlier work.
- Other AI sessions wrote some sentences of the first version. The session that checked the proofs supplied the comparison with the setting of PEPit in Section 1, two explaining sentences in Section 5 and a few words of the summary in `metadata.json`. The session that searched the literature wrote the account of its own search in `novelty_assessment.md`. The session that prepared the study for publication wrote the one-line description in `metadata.json`.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. One of these corrections, in version 3, added the argument in Section 8 on games in fewer than n dimensions.

The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check the text, the case of equality, the argument in Section 8 on games in fewer than n dimensions, the credit given to others, or whether the result is new.

The blind check described below was given the five parts of the theorem. It was not given the argument in Section 8 on games in fewer than n dimensions, which was added later.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
