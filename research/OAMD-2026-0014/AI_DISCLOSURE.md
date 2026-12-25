# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the first study (18 December 2026). The project records describe its lead agent as reconstructing the known
  guarantee, asking what one worst-case step forces, and proving that all later steps are worst-case and that the function is quadratic on the triangle
  spanned by the minimum and the first two points. It also wrote the first Lean proofs of these statements.
- **GPT-6.2 Sol** reviewed the written arguments of that first study and the match between the text and the Lean statements.
- **Claude Opus 5.6** prepared the first version of this edition. It found and proved the rectangle, the converse and the statement that nothing else is fixed (Theorems A and B).
  It wrote the Lean proofs for these, for the function class as defined in the source, for the statement about N steps and for dimension one, as well as the audit file, the numerical test,
  the literature comparison and the text. The Lean proofs of the guarantee and of the later steps are taken from the first study with small changes.

The records of who contributed what are incomplete. The earlier AI reviews concern earlier drafts and do not cover the new theorems or this text. Reviews by
AI systems do not replace expert review. Lean checks the formal statements only. It does not check the text, the credit given to others, or whether the result is
new.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.

The sessions that checked this study supplied the following.

- **The independent proof** found that the statement on N steps in Theorem C needs a starting point other than the minimum. The theorem now has this condition.
- **The check of the mathematics** supplied the credit to the book of Bertsekas in Section 10 and in `novelty_assessment.md`, the remark on the condition for the starting point in `theorem_mapping.md`, and the advice to say in Step 8 that the gradient at p + r is not zero.
- **The search for earlier work** supplied wording for the credits to Akaike, to Pronzato, Wynn and Zhigljavsky, to Taylor's thesis, and to Rotaru, Glineur and Patrinos, in Section 10 and in `novelty_assessment.md`. It also made the numerical comparison with the two functions of Taylor's thesis that `novelty_assessment.md` mentions.

Another separate session found the argument in Section 10 which shows, with the theorem of Wells, that the theorems follow in about a page from known results.

Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. A Claude Opus 5.6 session that read the published version 3 again found the two missing conditions that version 4 adds in Sections 2 and 10.
