# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version in one session on 25 December 2026. It found the conjecture in a paper of 2023, saw that the matrix is a classical matrix of moments, proved the conjecture and the bounds of order α,
  wrote the Lean files, the numerical test and the text, and searched for earlier work.
- **The session that reviewed the mathematics**, then on Claude Opus 5.5, supplied two passages: the reason in Step 9 why A − δE is positive semidefinite, and the description in Section 7 of how Lean proves Step 5.
- **The session that searched the literature** wrote the passage on its own search in `novelty_assessment.md`. Both sessions pointed out the theorem of Brickman, Hallenbeck, MacGregor and Wilken (1973) behind the formula in Step 7.
- No other AI system contributed to the proof, as far as the records show. The records of who contributed what are incomplete.
- Later versions contain corrections that other AI sessions made after further checks. The session that prepared version 3 ran on Claude Opus 5.6.

Lean checks the formal statements only. It does not check the bounds of order α, the uniqueness statement for the lower bound, the text, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
