# When are the bounds for alpha-convex functions of negative order sharp?

**Candidate discovery** · Complex analysis · OAMD-2026-0029 · version 2 · 2026-12-25

Alpha-convex functions are analytic functions on the unit disk, on a scale that includes starlike and convex functions. A 2026 preprint leaves open whether three coefficient bounds are sharp for negative alpha. A 2013 paper claimed this for two, with a gap in the proof. We show that all three are sharp when alpha is at most −2, and decide each case between −2 and 0, where the 2013 claim fails. We also complete half of a 2018 problem of Kazantsev and answer a question about a related family.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0029/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Bravo, Carrasco, Hernández and Venegas, arXiv:2606.21574v2, Remarks 3 and 4](https://arxiv.org/abs/2606.21574v2).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The introduction in plain words spoke of any analytic function. The bounds it names hold only for functions that are one-to-one. The word is now there.
- The text said that two steps of the proof "only" give an upper bound of 1 in a range that this study leaves open. They give a little more in part of it. The word is gone.
- A proof step is now explained more precisely. The proof that certain coefficients are not zero now gives the reason.
- No theorem and no Lean file changed. The argument of the proof is the same.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0029-v1/research/OAMD-2026-0029)
