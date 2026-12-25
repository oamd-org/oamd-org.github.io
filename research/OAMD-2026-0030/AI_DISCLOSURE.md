# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** did the research and prepared this edition. One session was given the question by another session of the same model. It read the sources, searched for later work, found the constructions and the proofs, wrote the Lean files and the programs, and wrote the text.
- A separate session of **Claude Opus 5.6** checked the claims without seeing our proofs. The closed form for the pair J, B in Section 6 comes from its report, which we read after the proofs were written.
- Another separate session of **Claude Opus 5.6** searched the literature. It found the 2005 paper of Gurvits and Samorodnitsky, which our own search had missed. We then read that paper and rewrote the claims and the credit.
- We know of no other AI system that contributed to this study.

The project's contributor records are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text, the upper bound for two real 2 by 2 matrices in Theorem 3(b), or the comparison with earlier work.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
