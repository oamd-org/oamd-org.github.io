# Linhart's conjecture on the variance of the width of zonotopes

**Verified note** · Convex geometry · OAMD-2026-0084 · version 2 · 2026-12-25

A zonotope is a sum of n segments in d-dimensional space, d≥2. Its width depends on the direction. In 1988 J. Linhart conjectured that regular zonotopes, where they exist, have the smallest variance of the width among all with the same n and mean width. This follows from a 2024 theorem by S. Borodachov and five co-authors on energies of weighted point sets, which does not mention the question. This note makes the link and gives a short proof with uniqueness, checked in Lean.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0084/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. Linhart, Über die Varianz der Breite von Zonotopen, Beiträge zur Algebra und Geometrie 27 (1988), conjecture on p. 61](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0027).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- For equal lengths, the proof in Linhart’s paper of 1988 already gives bound (a), except for the values of two constants that depend only on d, and shows that only regular zonotopes reach it. The text now credits this.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v1/research/OAMD-2026-0084)
