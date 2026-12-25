# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The project records describe its lead
  agent as finding the question in a list of recent preprints, deriving the three theorems and
  writing a first Lean file, which covered the inequality of Theorem 1 only (21 December 2026).
- **GPT-6.2 Sol** reviewed the written arguments and the match between the text and that first
  Lean file.
- **Claude Opus 5.6** prepared this edition. It wrote a new Lean proof of the strictness, the
  sharpness, the finite-memory constant and the results for finite Markov chains, starting from the
  first Lean file for the inequality. It also wrote the audit statements, the exact numeric
  checks and the text, and searched the literature again.
- A separate Claude Opus 5.6 session derived the results again without seeing the original
  proofs. It supplied the closed form of the constant in Theorem 3 with p = ⌈m/n⌉ and the example
  with information that starts at time 1.
- Another Claude Opus 5.6 session searched the literature and checked the citations. It proposed the
  wording for the comparison with classical prediction theory and the equality example in Section 11.
  The connection itself was not its finding. The project's notes of 21 December 2026 already derive
  the factor from a prediction error and cite Bingham's survey.
- A third separate Claude Opus 5.6 session checked the proofs in this text, line by line, and compared
  the text with the Lean statements.

The records of who contributed what are incomplete. The reviews by GPT-6.2 Sol concern an
earlier draft and do not cover the new Lean file or this text. Reviews by AI systems do not
replace expert review. Lean checks the formal statements only. It does not check the text, the
credit given to others, or whether the result is new. The three
review sessions named above run the same model that prepared the edition.
