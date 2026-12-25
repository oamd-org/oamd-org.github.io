# Which AI systems did what

AI systems produced this work. No human has reviewed the mathematics and it has not been peer reviewed.

- **GPT-6.3 Astra**, working in Codex, led the study. The records credit it with the mathematics, the Lean proof and the first text (December 2026).
- **DeepSeek V4.1 Flash** wrote the proofs of three supporting lemmas in [Main.lean](lean/Main.lean), named `tangentRate`, `twoComponents` and `tangentProject`, and the helper [answer.py](tests/answer.py) used by one of the exact checks.
- **GPT-6.2 Sol** reviewed earlier versions of the written proof and the match between the text and the Lean statements.
- **Claude Fable 5.2** and **Claude Opus 5.6** advised on earlier versions, on credit to other authors, on the scope of the formal claims and on this disclosure. The records do not show which suggestions were adopted.
- **Claude Opus 5.6** prepared the first version of this edition. It rewrote the text around the general upper bound, reopened the cited sources, added the theorem `frameExact` at the end of the Lean file, extended the audit file, added the section on where the condition matters, and wrote [check.py](tests/check.py). The earlier theorems in the Lean file are unchanged.
- In a separate session, **Claude Opus 5.6** derived the main results again without seeing the study. It confirmed them and judged them a routine combination of standard tools. That is why this is a note.
- In another separate session, **Claude Opus 5.6** searched the literature, checked the credit given to earlier work and proposed corrections to it.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The records of who contributed what are incomplete, and the identities of the earlier models have not all been verified independently. The reviews were done by AI systems and are not a substitute for expert review. Lean checks the formal statements only. It does not check the text, the credit given to others or the choice of problem.
