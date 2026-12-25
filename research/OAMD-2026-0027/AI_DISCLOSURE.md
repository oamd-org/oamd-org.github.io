# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **GPT-6.3 Astra**, working in Codex, led the earlier research. The project's earlier notes already contain the statement of parts (a) and (b) of the theorem and a written proof, which relied on a more general inverse theorem. It also led the study OAMD-2026-0002, whose Lean code is partly reused here.
- **GPT-6.2 Sol** checked that earlier written proof. It had no access to the literature.
- **Claude Opus 5.6** prepared the first version of this edition. It checked the wording of the 2018 paper, searched for later work, found the integral formula of Step 5, derived the closed formula of part (c), wrote the proof given here, wrote the new part of the Lean file, and ran the numerical and Lean checks.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

One exception to the independence described below: the session that searched the literature supplied the comparison with the papers of Coonce and Miller, Dziok, and Clunie, including the paragraph on reciprocals.

The project's records of earlier contributions are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text, the formulas of part (c), or the comparison with earlier work.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6.
One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the
citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in
`verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that
prepared this edition, and reviews by AI systems do not replace expert review.
