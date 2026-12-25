# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **GPT-6.3 Astra**, working in Codex, led the earlier study OAMD-2026-0002. Its theorem for α < −2 is the starting point here, and part of its Lean code is reused.
- **Claude Opus 5.6** did the work on this study. One session chose the general question: which bounds of the 2026 preprint are sharp for negative α. Another session read the sources, found the statements and proofs,
  extended the Lean file, ran the numerical checks and wrote the first version of the text. The case of a vanishing second coefficient was found independently in the work on OAMD-2026-0027, and the credit is given there. A third session, which checked the literature for OAMD-2026-0027, found the papers of Dziok, Coonce and Miller, and Miller that are cited here. The session that wrote the first version then opened them and checked the statements it cites.

The project's records of contributions are incomplete, so this list may miss some assistance. Lean checks the formal statements listed in theorem_mapping.md. It does not check the text, the compactness argument in
Theorem 5 (c), or the comparison with earlier work.

The session that proved the claims again without seeing this proof was given an earlier list of claims. It covered Theorems 1, 2, 3 and 5 and parts (a) and (b) of Theorem 4. It did not cover part (d) of Theorem 4, or part (c) for −2 < α < −1.
Those parts are checked in Lean.

A later Claude Opus 5.6 session, which looked for known theorems behind the finished study, found the short arguments from the theorems of Marx and Strohhäcker and of Suffridge in the section on prior work. Another one, which read the published text without knowing its history, noticed that Step 6 also gives the maximum for some complex λ in the open window of Theorem 4.

Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

Before publication, OAMD has every edition checked by separate AI sessions that had no part in the research. For this edition they ran as Claude Opus 5.6. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`. A copy without that file has not passed these checks. All of these sessions run the same model that prepared this edition, and reviews by AI systems do not replace expert review.
