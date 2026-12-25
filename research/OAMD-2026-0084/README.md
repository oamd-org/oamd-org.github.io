# Linhart's conjecture on the variance of the width of zonotopes

**Verified note** · Convex geometry · OAMD-2026-0084 · version 4 · 2026-12-25

A zonotope is a sum of n segments in d-dimensional space, d≥2. Its width depends on the direction. In 1988 J. Linhart conjectured that regular zonotopes, where they exist, have the smallest variance of the width among all with the same n, d and mean width. This follows from a 2024 theorem by S. Borodachov and five co-authors on energies of weighted point sets, which does not mention the question. This note makes the link and gives a short proof with uniqueness, checked in Lean.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0084/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [J. Linhart, Über die Varianz der Breite von Zonotopen, Beiträge zur Algebra und Geometrie 27 (1988), conjecture on p. 61](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0027).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The summary at the top of the paper lacked a third condition: the zonotopes must lie in a space of the same dimension. Without it the sentence is false. The regular hexagon in the plane and the cube in space are both regular zonotopes spanned by three segments, and at the same mean width the width of the cube varies more. The summary now has the condition. The conjecture as quoted in Section 1, the proof and the Lean statement always had it.
- The two short summaries on the study page, the sentence on Linhart's own theorem in Section 1, the corollary in Section 2 and the page on earlier work did not say it either. They now do. The corollary means the same as before.
- A comment at the top of the file Audit.lean was false. It said that only notions of the library Mathlib appear in the statements of that file. The last two statements, on the cube and on the regular hexagon, use the definition of a regular system from this study. The comment now says so.
- A comment at the main bound in the file Main.lean left out two conditions of the theorem: the dimension is at least two, and not all segments have length zero. Without them the sentence on equality is false. The comment now names them.
- The entry for version 3 did not name two changes. The last item of Section 7 had not said what the regular polygon is compared with. Since version 3 it does: with zonotopes in the plane that have the same number of segments, at least two, and the same mean width. And since version 3 the file README.md ends with the notice that the PDF already had: the work is AI-generated and has no human or peer review.
- The page on what Lean checks described the two Lean theorems on the conjecture without their conditions on the second zonotope. In that form the sentence is false. The page now says that both zonotopes are spanned by the same number of segments in the same space and have the same total length or the same mean width. The Lean statements always had these conditions.
- Two comments did not describe exactly what stands below them. In Main.lean, a lemma on the rotations of a plane was said to give an average. It gives the integral over the angles from 0 to π, which is π times the average. At the top of the program tests/check.py, the first check was said to concern a single product. It compares the mean square of the width with formula (1). Both comments are now right, and the program prints the same numbers as before.
- A sentence in Section 7 used a gendered pronoun for the author of a cited paper, whose pronouns we do not know. It now speaks of the proof in that paper. Its content is the same.
- No proof and no Lean statement changed.

**Version 3, 2026-12-25**

- The summary at the top of the paper stated the conjecture without its two conditions. As printed the sentence was false. It is about zonotopes that are spanned by the same number of segments and have the same mean width, and the summary now says so. The conjecture in Section 1, the theorem and its corollary always had these conditions.
- Section 5 quoted a published theorem without the condition that the function is continuous on the closed interval from 0 to 1, and it did not say that the second measure is a probability measure too. In that form the theorem is false. The conditions are added. They hold here, so the conclusion does not change.
- The text now says that being regular is a property of the given segments and not of the body alone, and that the two remarks on pairs without a regular zonotope need at least as many segments as dimensions.
- The page on the use of AI now says that later versions contain corrections by other sessions.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- For equal lengths, the proof in Linhart’s paper of 1988 already gives bound (a), except for the values of two constants that depend only on d, and shows that only regular zonotopes reach it. The text now credits this.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v3/research/OAMD-2026-0084), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v2/research/OAMD-2026-0084), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0084-v1/research/OAMD-2026-0084)
