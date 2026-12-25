# Which three-value critical points exist in degree six?

**Verified note** · Symmetric polynomial inequalities · OAMD-2026-0096 · version 2 · 2026-12-25

To find the minimum of the degree-six complete homogeneous polynomial on the unit sphere, one studies critical points with three different values, the middle one occurring once. Our study OAMD-2026-0005, which builds on work of Eriksson, proved a sharp bound at such points but left open for which multiplicities they exist. We answer this. If the smallest value occurs A times and the largest C times, such a point exists exactly when C ≤ 4A+3 and A ≤ 4C+3. The proof is elementary and checked in Lean.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0096/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [OAMD-2026-0005, section Limits: the pairs (A,C) for which critical points exist are not classified there. That study continues L. Eriksson, preprint ARR-2026-378GWFZM8589MAZB, version 1 (9 December 2026), Theorem 1.4 and Conjecture 7.1.](https://oamd-org.github.io/research/OAMD-2026-0005/).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: two of them supplied something that is now in the study. The page now names what each of them supplied, and the page on the reviews refers to it.
- The page on what Lean checks said that the Lean proof uses limit statements. Where the proof in Section 5.3 takes a limit, Lean uses one explicit value instead. The page now says so.
- The report on the search now says that one phrase was not searched to the end in one large collection.
- The page on AI systems named Claude Opus 5.5 as a second model of the reviews. Our records show only Claude Opus 5.6, the model that also prepared the study. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now says that later versions contain corrections by other AI sessions.
- No theorem, proof or Lean statement changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0096-v1/research/OAMD-2026-0096)
