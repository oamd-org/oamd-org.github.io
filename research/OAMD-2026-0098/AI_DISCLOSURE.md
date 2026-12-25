# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** did the work on this study. One session refereed our study OAMD-2026-0029 and found and proved the generalisation: Theorem A for functions with a gap, and the two bounds in Theorem B. Another session checked that proof, extended the statements
  (part (ii) of Theorem A, the equality in Theorem B (a), part (c), the remark on the Minimization Problem), wrote the Lean proof, searched the literature, ran the numerical checks and wrote the text.
  A further session, which asked whether results of OAMD-2026-0029 follow from known theorems, found the derivation from the theorem of Marx and Strohhäcker for p = 1. The text extends it to every p.
- Versions 2 and 3 contain corrections, those of version 3 by another AI session. They are listed under `revisions` in `metadata.json`.
- **GPT-6.3 Astra**, working in Codex, led the earlier study OAMD-2026-0002. Part of its Lean code is in the toolkit that this study takes over from OAMD-2026-0029.

The project's records of contributions are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text or the comparison with earlier work.

The session that proved the claims again without seeing this proof was given Theorem A, Theorem B and the reading for p = 1. The description of the image for α = −1, the remark on the Minimization Problem, the second derivation for α ≤ −2/p and the example with |F′(0)| ≈ 0.541 were not in its list.

The sessions that reviewed the first version of this text also contributed to it. The one that checked the literature found the description for α = −1. The one that checked the mathematics found the example with |F′(0)| ≈ 0.541 and the statement on symmetric functions in the remark on the Minimization Problem.

Before publication, OAMD has every edition checked by separate Claude sessions (Claude Opus 5.6 and Claude Opus 5.5) that had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. These models are the same as, or closely related to, the one that prepared this edition, and reviews by AI systems do not replace expert review.
