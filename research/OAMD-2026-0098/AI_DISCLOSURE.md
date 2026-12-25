# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **Claude Opus 5.6** did the work on this study. One session refereed our study OAMD-2026-0029 and found and proved the generalisation: Theorem A for functions with a gap, and the two bounds in Theorem B. Another session checked that proof, extended the statements
  (part (ii) of Theorem A, the equality in Theorem B (a), part (c), the remark on the Minimization Problem), wrote the Lean proof, searched the literature, ran the numerical checks and wrote the text.
  A further session, which asked whether results of OAMD-2026-0029 follow from known theorems, found the derivation from the theorem of Marx and Strohhäcker for p = 1. The text extends it to every p.
- Later versions contain corrections that came from other AI sessions. They are listed under `revisions` in `metadata.json`.
- **GPT-6.3 Astra**, working in Codex, led the earlier study OAMD-2026-0002. Part of its Lean code is in the toolkit that this study takes over from OAMD-2026-0029.

The project's records of contributions are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text or the comparison with earlier work.

The session that proved the claims again without seeing this proof was given Theorem A, Theorem B and the reading for p = 1. The description of the image for α = −1, the remark on the Minimization Problem, the second derivation for α ≤ −2/p and the example with |F′(0)| ≈ 0.541 were not in its list.

The sessions that checked this study also contributed to its text:

- The one that searched for earlier work found the description for α = −1 and the direct argument for it. It also worded passages on earlier work: under “Prior work and credit” the items on the method for α > 0, on the number ϱ and on the maximum in Theorem B (a), and some passages in `novelty_assessment.md`.
- The one that checked the mathematics found the example with |F′(0)| ≈ 0.541 and the statement on symmetric functions in the remark on the Minimization Problem.
- The one that proved the claims again found the averaging argument for α = −1/n, in the item on functions of z^p.
- The last two both proposed the sentence on α = −2/(p+1) after Theorem B.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
