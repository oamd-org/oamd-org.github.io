# The earth mover's correlation of a bivariate normal pair

**Verified note** · Mathematical statistics · OAMD-2026-0091 · version 2 · 2026-12-25

The earth mover's correlation measures the work of moving mass to make two random quantities independent. In 2020 Móri and Székely conjectured its value for jointly normal pairs. Where the conjecture fails, we give the exact value in closed form, for the Manhattan distance. This has a written proof only. The conjecture holds when the standard deviations differ enough for the given correlation. For equal variances it fails except at correlation 0, 1 and −1. This range follows quickly from a classical duality theorem. Lean checks it for normalised pairs.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0091/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [T. F. Móri and G. J. Székely, The Earth Mover's Correlation, arXiv:2009.04313v1, Conjecture 1; Annales Univ. Sci. Budapest., Sect. Comp. 50 (2020), p. 260](https://arxiv.org/abs/2009.04313v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The summary said that the measure is how much mass must move. It is the work of moving the mass, that is, mass times distance. The other pages had this right.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0091-v1/research/OAMD-2026-0091)
