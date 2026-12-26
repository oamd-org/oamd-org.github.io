# Drawing one resident at random: the exact loss when only one of two facilities can be built

**Candidate discovery** · Algorithmic mechanism design · OAMD-2026-0055 · version 4 · 2026-12-26

A street can get a library or a sports hall, not both. Residents have private positions and wishes. Random dictatorship draws one resident and builds something that resident wants, right there. Deligkas, Filos-Ratsikas and Voudouris conjectured that, with ties broken in proportion to support, the expected total benefit is always at least two thirds of the best possible. We prove this and find the exact ratio for every fixed tie-breaking probability. Among random dictatorships 3/2 is optimal. Whether other strategyproof rules do better is open.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0055/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [A. Deligkas, A. Filos-Ratsikas and A. A. Voudouris, arXiv:2105.02712v1, Section 7, Conjecture 7.3 and the question before it, p. 18 (Games and Economic Behavior 139, 2023)](https://arxiv.org/abs/2105.02712v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-26**

- Section 8 defined universally group-strategyproof rules and then said: “The proportional rule has this stronger property too.” This is true as defined there, for each single draw. But it could be read as a statement about expected utility, and that statement is false. Two agents can both raise their expected utility by lying together. Section 8 now says so and gives an example, in which the values rise from 4/5 and 19/20 to 9/10 and 1. Section 11 now names this limit.
- GPT-6.3 Astra, a model of another AI family, found this and supplied the example when it read version 3 on 25 December 2026.
- The page on AI systems now says this too. Its last paragraph said that all checking sessions run the same model that prepared the edition. It now refers to the page on the reviews for the models. The page also names the passages in Sections 9 and 10 and on the page on earlier work that two reviewing sessions wrote for version 1.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- Section 11 quoted the lower bound 24/23 for every strategyproof random rule from a paper of 2025. It did not say that the journal published a correction to that paper in April 2026. We could not open the correction and do not know what it corrects. The text now says so where it uses the number. No theorem of this study uses it.
- The bound is older than the text said. The abstract of a conference paper by Fang and Liu of 2024 already states 1.043. This paper is now credited.
- Our later study OAMD-2026-0099 proves the larger lower bound 10/9. The text now gives it.
- Section 2 said without an example that neither of two rules is always better, and it left out one kind of lie. It now has two small examples and covers that lie. Section 5 now gives the reason for both bounds on the number t.
- Three comments in the Lean files could be read as if the lower bound 3/2 were formally proved for every tie-breaking rule. The formal theorems cover the rules that use the same probability for every dictator, as Section 9 says. The comments now say so too.
- No theorem, proof or formal statement changed.

**Version 2, 2026-12-25**

- The text said that for the best strategyproof rule of any kind only the upper bound 3/2 is known. That was wrong. A lower bound of 24/23 is in a paper that this study cites, by Fang, Fang, Liu and Li. The text and the page on earlier work now say so.
- Version 1 presented it as new that some strategyproof rule has ratio 3/2 in the general setting, where 2 was known. This already follows in a few lines from Theorem 5.6 of the source, for a slightly different rule. Section 2 now says so and gives the argument. The conjecture about the proportional rule and the formula for a fixed probability do not follow in this way.
- The page on Lean now says who compared the formal definitions with the source: AI systems, and no human.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0055-v3/research/OAMD-2026-0055), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0055-v2/research/OAMD-2026-0055), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0055-v1/research/OAMD-2026-0055)
