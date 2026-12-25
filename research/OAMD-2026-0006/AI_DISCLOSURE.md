# AI disclosure

This work was produced by AI systems. No human has checked the mathematics, and there has been no peer review.

- **GPT-6.3 Astra**, working in Codex, led the original study in December 2026: the choice of question, the first bound, the refinement with the additive term, the sharpness argument and most of the Lean proof.
- **GPT-6.2 Sol** reviewed the statement, the proof and the prior work of the earlier version of the bound.
- **DeepSeek V4.1 Flash** is recorded in the project for some Lean proof bodies and tests. The records we read do not say which parts of this study came from it.
- **Claude Fable 5.2** and **Claude Opus 5.6** gave advice on earlier stages of the project.
- **Claude Opus 5.6** prepared the first version of this edition. It wrote the exposition and the numerical checks and searched the literature. It also added the following to the Lean file: the existence of an orthonormal eigenbasis, the subdivided star as an actual tree, the transfer of its
  spectrum to every eigenbasis, the version of the bound for small orders, and the leaf form for every tree of diameter at least four. The comparison with the path was added then as well.
- One of the reviewing sessions named at the end was given only the claims. It derived bounds (1) and (2) and the optimality of both constants again on its own, and tested them on all trees with at most ten vertices. It found no failure for $n\ge2$. Its remarks led to the
  exact ranges of $n$ stated here. This is not independent human confirmation.

The contributor records are incomplete. The names above are those the records show, and we cannot confirm which model produced each step.

Lean checks the statements listed in theorem_mapping.md. It does not check the prose, the literature comparison or the numerical tables.

Three separate Claude Opus 5.6 sessions reviewed the first version. One of them also searched the literature, proposed wording for the comparison with earlier work, and supplied the example of the path on four vertices after Corollary 3. Another found the published bound for sums of eigenvalues, derived its form (6) for trees, wrote most of the passage that compares it with (5), and worded the passage on cores that contain leaves. The third proposed corrections at most. All three run the same model that prepared it.

Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.
