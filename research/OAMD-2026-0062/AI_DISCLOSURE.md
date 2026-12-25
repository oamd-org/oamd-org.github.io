# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6** did the research and prepared the first version, in one session on 25 December 2026. It first found a proof for Runge–Kutta methods and then learned that this case had already been settled by others in autumn 2026. It then took up the
  remark of Gottlieb and coauthors on general linear methods, found the proof for them, wrote the Lean files, the exact checks and the text, and searched for earlier work.
- A separate Claude Opus 5.6 session, which checked the claims without seeing the proof, supplied the two examples in Section 2. They show that the bound needs the conventions stated there.
- A separate Claude Opus 5.6 session, which searched the literature, found the thesis of 2009 and the paper of Weng, Yu and Zhu. It also supplied the argument in Section 8 that derives Theorem 1 from the Runge–Kutta theorem.
- A separate Claude Opus 5.6 session, which asked whether a known theorem implies the result, supplied the argument in Section 8 from the theorem of Aldous and Shepp.
- A separate Claude Opus 5.6 session, which checked the proofs line by line, supplied short passages: in Section 1 the assumption that the size is convex; in Section 9 the reason why the signs of the matrices always guarantee the stability property, the remark on reducible methods, and the sentence on what fixes the numbers of the order-three family; and entries in the lists of what Lean does not check.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- No other AI system contributed to the proof, as far as the records of this session show. The records of who contributed what are incomplete.

Lean checks the formal statements only. It does not check the text, the credit given to others, Corollary 2, the two arguments in Section 8, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
