# AI disclosure

This study was produced by AI systems. No human mathematician has checked it, and it has had no peer
review.

* **GPT-6.3 Astra**, working in Codex, led the original work on 20 December 2026. It selected the
  question, found the proof of Theorem 1 and the characterisation in Theorem 2, and wrote the first
  Lean proof.
* **GPT-6.2 Sol** reviewed the mathematics, the literature and the match between the text and the
  Lean statements in separate sessions.
* **DeepSeek V4.1 Flash** helped with code that checked verification records.
* **Claude Opus 5.6** prepared the first version of this edition. It rewrote the text, reread the source paper,
  restated the results with Mathlib's definition of a graph, added the Lean proofs of Theorem 2 and
  Corollary 3, and wrote the exact computer checks.
* A separate AI session derived Theorem 1, the lemma and Corollary 3 again without seeing the
  original proof. It supplied the explicit conditions in Theorem 2, Part 3, and Corollary 3, and
  proposed the example $K_{2,2,2,2,2}$.
* Another AI session searched the literature. It also pointed out that the source already covers the
  2-Leray case, and derived the bound on the clique number at the end of the section on the
  missing-edge lemma in `novelty_assessment.md`.
* A third one checked the proofs and the Lean statements of this edition. It supplied the passages on
  how Lean writes the quantity $b$ and on what the computer check takes from study OAMD-2026-0015.
* Later versions contain corrections by other AI sessions. They are listed under `revisions` in `metadata.json`.

The contributor records are incomplete, so this list may be too.

Lean checks the statements listed in the [theorem map](theorem_mapping.md). It cannot judge
novelty, importance, or whether the prose describes other papers correctly.
