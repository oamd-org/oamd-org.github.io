# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version, in one session on 25 December 2026. It found the question in a recent
  preprint, derived the lower bound and the extremal instances, wrote the Lean files, the numerical checks and the text, and searched
  for earlier work. That search found Wang's preprint on two constraints after the proof was finished. The text was then written to give credit
  for that case.
- Later sessions of the same model, which checked the study, found the shorter proof of the line lemma (end of Section 4,
  Step 2) and the numbers W in Section 5, Step 1.
- Two of the three sessions described in the last paragraph also wrote some of the words. The search for earlier work rewrote the first
  point of Section 8, added references 3 and 4, wrote parts of `novelty_assessment.md`, and asked for “3 to 15” instead of “2 to 15” in the title.
  The check of the mathematics wrote, among other passages, two sentences on why the region of the example is bounded (Section 5, Step 2,
  and Section 6) and three short reasons in the proofs (Section 4, Step 2, and Section 5, Step 1).
- Later versions contain corrections that other AI sessions made after further checks. They are listed under `revisions` in `metadata.json`.
- No other AI system contributed to the proof, as far as our records show. The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check the text, the credit given to others, Theorem 3, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
