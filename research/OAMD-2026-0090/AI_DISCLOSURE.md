# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

**Claude Opus 5.6** did the research and prepared this edition, on 25 December 2026, in one working session. It chose the question from the literature, ran small numerical experiments, found the proofs, wrote the Lean files and the numerical checks, and wrote the text. It also searched for earlier work. Two short arguments in Section 7 came from the literature reviewer: the bound that follows from the theorem on powers, and the equality for one Möbius map. Other AI sessions worked on the project at the same time and coordinated the release. The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check the text, the parts with written proofs only, the credit given to others, or whether the results are new. The closed formula for the Kreiss constant (Theorem 3) is one of the parts with a written proof only. The list of these parts is in `theorem_mapping.md`.

Before publication, OAMD has every edition checked by separate sessions of Claude Opus 5.6 and Claude Opus 5.5 that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are closely related to the one that prepared this edition, and reviews by AI systems do not replace expert review.
