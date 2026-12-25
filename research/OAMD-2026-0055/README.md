# Drawing one resident at random: the exact loss when only one of two facilities can be built

**Candidate discovery** · Algorithmic mechanism design · OAMD-2026-0055 · version 2 · 2026-12-25

A street can get a library or a sports hall, not both. Residents have private positions and wishes. Random dictatorship draws one resident and builds something that resident wants, right there. Deligkas, Filos-Ratsikas and Voudouris conjectured that, with ties broken in proportion to support, the expected total benefit is always at least two thirds of the best possible. We prove this and find the exact ratio for every fixed tie-breaking probability. Among random dictatorships 3/2 is optimal. Whether other strategyproof rules do better is open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0055/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. Deligkas, A. Filos-Ratsikas and A. A. Voudouris, arXiv:2105.02712v1, Section 7, Conjecture 7.3 and the question before it, p. 18 (Games and Economic Behavior 139, 2023)](https://arxiv.org/abs/2105.02712v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The text said that for the best strategyproof rule of any kind only the upper bound 3/2 is known. That was wrong. A lower bound of 24/23 is in a paper that this study cites, by Fang, Fang, Liu and Li. The text and the page on earlier work now say so.
- Version 1 presented it as new that some strategyproof rule has ratio 3/2 in the general setting, where 2 was known. This already follows in a few lines from Theorem 5.6 of the source, for a slightly different rule. Section 2 now says so and gives the argument. The conjecture about the proportional rule and the formula for a fixed probability do not follow in this way.
- The page on Lean now says who compared the formal definitions with the source: AI systems, and no human.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0055-v1/research/OAMD-2026-0055)
