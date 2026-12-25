# The Kreiss constant of a 2×2 matrix and its largest transient growth

**Verified note** · Control theory · OAMD-2026-0090 · version 2 · 2026-12-25

A stable linear system can grow before it decays. The Kreiss constant estimates the peak without following the solutions. A monograph of November 2026 asks how large the ratio of peak to Kreiss constant can be for 2×2 matrices. The supremum is 2, and it is not attained. If the constant is at most K ≥ 1, the largest possible peak is K + √(K² − 1). Lean checks both statements. The analogous exact constant for powers was already public. A formula for the constant has a written proof only.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0090/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. Kaupp, The Non-Normal Paradigm: Physics of Collapse, monograph, Zenodo, 25 November 2026, Section 12.7, item 4, and Section 13.8, O12.4](https://doi.org/10.5281/zenodo.24524962).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- Version 1 did not say that two short arguments in Section 7 came from the AI session that reviewed the literature: the bound that follows from the theorem on powers, and the equality for one Möbius map. The page on AI systems now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0090-v1/research/OAMD-2026-0090)
