# A local clique bound for the spectral radius

**Verified note** · Spectral graph theory · OAMD-2026-0007 · version 2 · 2026-12-25

We bound the spectral radius of a graph in terms of its cliques up to size s ≥ 2. Each s-clique has a weight that depends only on s and the size of the largest clique around it. If the weight for one such size is lowered and nothing else changes, the bound fails for some graph. This sharpens a bound that uses the counts alone. If all clique counts are known, an older bound is at least as strong. So this is a note, not a discovery.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0007/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Theorem 1 of Bollobás and Nikiforov, Cliques and the spectral radius, and the local version for edges by Liu and Ning. The question was whether the intermediate clique sizes also have a local version.](https://arxiv.org/abs/math/0608453).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 2, 2026-12-25**

- The summary and the introduction said that each clique of size s has its own weight and that no weight can be lowered if the bound is to hold for every graph. Read literally, this was false: in a single graph with room to spare, the weight of one clique can be lowered a little, and the bound still holds for every graph. The text now says what is proved. The weight depends only on s and on the size of the largest clique around the given one. If the weight for one such size is lowered and nothing else is changed, the inequality fails for some graph. The theorem always said this.
- The headline formula now says that s is at least 2 and that the last sum runs over the cliques of size s.
- The page on earlier work compares our bound with the bound from all cliques. It now says that the graph must have an edge and that s is at least 2.
- The page on the use of AI said that one session prepared this edition. That is true of the first version only, and the page now says so.
- No theorem, proof or Lean file changed.

Earlier versions: [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0007-v1/research/OAMD-2026-0007)
