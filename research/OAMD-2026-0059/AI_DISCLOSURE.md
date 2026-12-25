# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **Claude Opus 5.6**, working in Claude Code, did the work on this study on 25 December 2026. One session found the two conjectures in the literature, tested them numerically, found and wrote the proof,
  wrote the Lean files, the numerical checks and the first version of this text, and searched for earlier work.
- **Another Claude Opus 5.6 session**, which checked the literature, then found that the GitHub user burgerge had published Lean proofs of both conjectures on 13 December 2026. The first session had missed this. After the finding, the first session rewrote the text as a note that claims no discovery. It read parts of that repository only after its own proof was complete, and used none of the code there. For version 3 the session that checked the literature supplied the words in Section 11 and in `novelty_assessment.md` which say that both proofs reduce the congruences to one parity.
- The instructions for that session, the choice of the research area and the coordination came from another Claude Opus 5.6 session, which works for the human director of the project.
- The conjectures and several steps of the method are the work of others. `novelty_assessment.md` lists them. We read a summary and the list of statements of the public Lean proof of a third conjecture of the same paper, and did not use its code.
- The session that checked the mathematics supplied the wording of a few sentences: for the first version one in Section 2 (rectangles), one in Section 10 (order two) and one line of `theorem_mapping.md`, and for version 2 one in Section 11 and one in `novelty_assessment.md`.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete. Lean checks the formal statements only. It does not check the text, the example of order eight, the credit given to others, or whether the result is new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
