# A sharper guarantee for the random threshold dictator in obnoxious facility location

**Candidate discovery** · Algorithmic game theory · OAMD-2026-0068 · version 4 · 2026-12-25

Residents of a street report their positions. A rule should place an unwanted facility far away in total, without rewarding false reports. In 2026 Chan, Lin and Wang analysed a lottery and proved that the best total distance is at most 1.47359 times the expected one. They asked whether a sharper certificate can do better. We lower this bound to 1.43534 for their parameter and to 1.43083 for another one, and no parameter gets below 1.4303. This is a sharper analysis of a known mechanism, not a new mechanism.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0068/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Chan, Lin and Wang, arXiv:2609.07261v1, Section 5 (Conclusion), p. 18: whether a sharper kernel certificate can improve the guarantee for the same random-threshold dictator mechanism](https://arxiv.org/abs/2609.07261v1).

AI-generated. No human or peer review. Novelty is not established.

## What changed

**Version 4, 2026-12-25**

- The page on the reviews said about the review of earlier work: “… and found no smaller factor for this game, for this mechanism or any other.” That was wrong or not exact. It now says: “… and found no smaller factor for this game in the literature.”
- The page on AI systems called the models of the reviews closely related to the one that prepared the study. That said too little: some of the reviews ran on the same model. The page now refers to the page on the reviews, which names the models.
- The page on AI systems now also says where the text has words from the session that checked the mathematics, and that the checking sessions had no other part in the research.
- No theorem, proof or Lean statement changed.

**Version 3, 2026-12-25**

- The proof of part (c) divides by the expected welfare, but did not say why it is not zero between the two ends of the range of the parameter. It now gives the reason. The Lean proof had it.
- The proof of Lemma 1 uses a reflection. It now says that the reflected rule differs from the rule at one single threshold, which does not matter.
- Section 1 said that the older mechanism with ratio 3/2 is from 2013. That is the year of the journal paper. The source says that preliminary work appeared in 2011, and the text now says so.
- A comment in the Lean file named a condition that the theorem below it does not have. The comment is corrected.
- The record of the search now includes two later searches, which found no earlier improvement. The page on the AI systems now says that one session prepared the first version only.
- No theorem or proof in Lean changed. The results are the same.

**Version 2, 2026-12-25**

- The record of the search said that only news feeds and a list of publications came up on GitHub. Three pull requests in a public project came up as well. They are about the other question of the source. The record now names them.
- The sentence on the best known upper bound now refers to the literature only. Another law for the threshold may do better, as Section 9 says.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0068-v3/research/OAMD-2026-0068), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0068-v2/research/OAMD-2026-0068), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0068-v1/research/OAMD-2026-0068)
