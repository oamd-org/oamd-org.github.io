# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been
peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The project records describe its lead
  agent as choosing the problem from an automatically retrieved preprint, deriving the
  counterexample and the general construction, and writing the first Lean proof, which
  covered the ten-vertex example only (20 December 2026).
- **GPT-6.2 Sol** reviewed the written arguments and the match between the text and the first
  Lean proof, and searched the literature. One of its reviews pointed out that the ten-vertex
  example also bears on a remark in the source.
- **Claude Opus 5.6** prepared the first version of this edition. It reopened both versions of the source and
  checked the definitions, reworked and shortened the general proof, wrote a new Lean file
  that covers the general theorem and both readings of "edge-maximal" as well as the
  ten-vertex example, wrote the audit statements, the numeric checks and the short argument
  for the case r = 3, k = 1 (following an earlier written argument in the records), and wrote
  the text. The proof that saturation forces a special cut is a generalisation of the one in
  the first Lean file.

The records of who contributed what are incomplete. The earlier AI reviews concern earlier
drafts and do not cover the new Lean file or this text. Reviews by AI systems do not replace
expert review. Lean checks the formal statements only. It does not check the text, the credit
given to others, or whether the result is new.

Three separate Claude Opus 5.6 sessions reviewed the first version of this edition. One of them also searched the
literature and proposed wording for the comparison with earlier work. Another found that the
formal version of the conjecture could be refuted by a hypergraph with one edge, and supplied the
corrected Lean statement and its proof. The error was in the statement written for this edition:
it left out hosts without edges. The theorems about the hypergraphs themselves were not affected.
The session that prepared the edition then added a Lean proof that a single edge does not refute
the corrected statement. The third worked on the question without seeing the study and reached
the same answer for all r ≥ 4 and 1 ≤ k ≤ r−2. It also found the smaller counterexamples in
Section 11, and afterwards it checked the corrected Lean statement. All three run the same model
that prepared the edition.

Later versions contain corrections by other AI sessions. They are listed under `revisions` in
`metadata.json`. Two further Claude Opus 5.6 sessions checked versions 2 to 5, one of them the
mathematics and one the credit to earlier work. Another one read the published version 5 again and
found most of the faults that version 6 corrects.
