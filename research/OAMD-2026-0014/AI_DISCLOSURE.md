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

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that
prepared this edition, and reviews by AI systems do not replace expert review.

The literature check of an earlier draft proposed wording for the credit to earlier work, which this edition uses. It also made the numerical comparison with Taylor's formulas that the novelty assessment mentions.

Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`. A Claude Opus 5.6 session that read the published version 3 again found the two missing conditions that version 4 adds in Sections 2 and 10.
