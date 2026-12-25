# A sharper guarantee for the random threshold dictator in obnoxious facility location

**Candidate discovery** · Algorithmic game theory · OAMD-2026-0068 · version 2 · 2026-12-25

Residents of a street report their positions. A rule should place an unwanted facility far away in total, without rewarding false reports. In 2026 Chan, Lin and Wang analysed a lottery and proved that the best total distance is at most 1.47359 times the expected one. They asked whether a sharper certificate can do better. We lower this bound to 1.43534 for their parameter and to 1.43083 for another one, and no parameter gets below 1.4303. This is a sharper analysis of a known mechanism, not a new mechanism.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0068/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Chan, Lin and Wang, arXiv:2609.07261v1, Section 5 (Conclusion), p. 18: whether a sharper kernel certificate can improve the guarantee for the same random-threshold dictator mechanism](https://arxiv.org/abs/2609.07261v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 2, 2026-12-25**

- The record of the search said that only news feeds and a list of publications came up on GitHub. Three pull requests in a public project came up as well. They are about the other question of the source. The record now names them.
- The sentence on the best known upper bound now refers to the literature only. Another law for the threshold may do better, as Section 9 says.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0068-v1/research/OAMD-2026-0068)
