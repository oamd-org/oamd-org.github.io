# Convex sets of state overlaps and graphs without a K4 minor

**Verified note** · Quantum information theory · OAMD-2026-0038 · version 2 · 2026-12-25

Put a quantum state on every vertex of a graph and record, on every edge, the overlap of its two states. A 2025 thesis states that the possible lists always form a convex set, and makes related conjectures. The set is convex exactly when the graph has no K4 minor. This follows quickly from published results, but we have not seen it stated. We add an inequality for four mixed states, and the failure on the triangle for states with one common eigenbasis.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0038/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [R. Wagner, Coherence and contextuality as quantum resources, PhD thesis, arXiv:2511.16785v1, Conjectures 7.22, 7.23 and 7.39 and the first open problem on p. 200](https://arxiv.org/abs/2511.16785v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Version 1 claimed too much. The main theorem (Theorem 2) follows in a few lines from published results. The text now gives this derivation and says what is left: the inequality for four mixed states (Theorem 3), and the triangle for states with one common eigenbasis. The study is now called a note.
- The abstract of a Zenodo record of Zixuan He of 30 November 2026 announced the test on cycles for pure states (Corollary 4). We had missed it and now credit it.
- A third paper is now named that describes the values of incoherent states differently from Theorem 1.
- The statement on the AI systems named one model for the checks of all studies. It now names the model for the checks of this study only.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0038-v1/research/OAMD-2026-0038)
