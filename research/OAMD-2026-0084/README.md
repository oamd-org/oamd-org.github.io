# Linhart's conjecture on the variance of the width of zonotopes

**Verified note** · Convex geometry · OAMD-2026-0084 · version 3 · 2026-12-25

A zonotope is a sum of n segments in d-dimensional space, d≥2. Its width depends on the direction. In 1988 J. Linhart conjectured that regular zonotopes, where they exist, have the smallest variance of the width among all with the same n and mean width. This follows from a 2024 theorem by S. Borodachov and five co-authors on energies of weighted point sets, which does not mention the question. This note makes the link and gives a short proof with uniqueness, checked in Lean.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0084/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. Linhart, Über die Varianz der Breite von Zonotopen, Beiträge zur Algebra und Geometrie 27 (1988), conjecture on p. 61](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0027).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 3, 2026-12-25**

- The summary at the top of the paper stated the conjecture without its two conditions. As printed the sentence was false. It is about zonotopes that are spanned by the same number of segments and have the same mean width, and the summary now says so. The conjecture in Section 1, the theorem and its corollary always had these conditions.
- Section 5 quoted a published theorem without the condition that the function is continuous on the closed interval from 0 to 1, and it did not say that the second measure is a probability measure too. In that form the theorem is false. The conditions are added. They hold here, so the conclusion does not change.
- The text now says that being regular is a property of the given segments and not of the body alone, and that the two remarks on pairs without a regular zonotope need at least as many segments as dimensions.
- The page on the use of AI now says that later versions contain corrections by other sessions.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- For equal lengths, the proof in Linhart’s paper of 1988 already gives bound (a), except for the values of two constants that depend only on d, and shows that only regular zonotopes reach it. The text now credits this.
- No theorem, proof or Lean file changed.

Earlier versions: [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v2/research/OAMD-2026-0084), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v1/research/OAMD-2026-0084)
