# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it
has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The records credit it
  with the mathematical argument, the Lean proof and the first paper
  (18 December 2026), and with the comparison in Step 6 (21 December 2026).
- **GPT-6.2 Sol**, in separate sessions, challenged the statement, reviewed the
  proof and its match with Lean, and searched for earlier work. A later review
  pointed out that the bound from all cliques is stronger in the worked
  example, and another checked the written proof of Step 6.
- **DeepSeek V4.1 Flash** wrote test code for weighted graphs during the study.
- **Claude Opus 5.6** prepared the first published version. It rewrote the derivation, reopened
  the cited sources that were available, corrected the credit for the bound from all cliques, added
  the remark on common neighbours, restated the theorem for Mathlib's graphs in
  the audit file, and wrote the numeric checks. The Lean proof file is
  unchanged from the original study.
- **Three separate Claude Opus 5.6 sessions** reviewed that version. One of them
  searched the literature and proposed wording for the comparison with earlier
  work. Another proposed corrections to the text and the summary, which that
  version adopts. All three run the same model that prepared it.
- Later versions contain corrections by other AI sessions. They are listed under
  `revisions` in `metadata.json`.

The records of who contributed what are incomplete. The reviews were done by
AI systems and are not a substitute for expert review. Lean checks the formal
statements only. It does not check the text, the credit given to others or
the choice of problem.
