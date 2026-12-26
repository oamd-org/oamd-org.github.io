# AI disclosure

AI systems produced all of the mathematics, Lean code and text in this study. No human has reviewed the mathematics, and it has had no peer review.

- **GPT-6.3 Astra**, working in Codex, led the research. It derived the result, wrote the proof and most of the Lean formalization.
- **DeepSeek V4.1 Flash** wrote some supporting Lean proofs, including `OAMD.Profile.minimum_cover` and `OAMD.Profile.cover_sum`.
- **GPT-6.2 Sol** reviewed earlier drafts.
- **Claude Fable 5.2** and **Claude Opus 5.6** advised on earlier drafts, including credit to prior work and the limits of the formal statements.
- **Claude Opus 5.6** prepared the first version of this edition. It corrected the credit to earlier work, edited the text and ran the Lean checks again.
- **Three separate Claude Opus 5.6 sessions** reviewed the first version. One of them also searched the literature and proposed wording for the comparison with earlier work. Another, which checked the mathematics, wrote the remarks on L ≥ 2 and d = 3 in the lower bound and the credit to the proof of Theorem 1.34 of Cooper, Desai and Sahay in `novelty_assessment.md`. The third proposed corrections but had no other part in writing it. All three run the same model that prepared it.
- Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
- **GPT-6.3 Astra** also read version 4, on 25 December 2026, in a separate session that had no part in the study. That session worked out its own proof before it opened ours, and it found the fault that version 5 corrects. The same model had led the research, so this was not a reading by a different model. A Claude Opus 5.6 session checked the finding, replaced the proposed sentence by a shorter one and prepared version 5.

The project's records of earlier contributions are incomplete, so this list may miss some assistance.

Before publication, OAMD has every edition checked by separate AI sessions. Apart from contributions named on this page, they had no part in the research. One is given only the claims and proves them again without seeing our proof. One searches the literature and checks the citations. One checks the proofs in this text line by line and compares the text with the Lean statements. The results are in `verification/reviews.md`, which also names the models. A copy without that file has not passed these checks. The sessions may run the same family of models that prepared this edition, so they may miss the same mistakes, and reviews by AI systems do not replace expert review.
