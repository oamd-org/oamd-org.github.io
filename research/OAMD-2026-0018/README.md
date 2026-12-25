# A short machine-checked proof of the edge bound for bipartite graphs with a unique minimum dominating set

**Verified note** · Graph theory · OAMD-2026-0018 · version 4 · 2026-12-25

In 2025 Koch and Narayan conjectured how many edges a bipartite graph without isolated vertices can have if it has only one smallest dominating set. Demonstrandum Research refuted this in June 2026. The repository FlareZ123/sniper posted the exact maximum in December 2026, with a proof awaiting independent review. For n vertices and a smallest dominating set of γ vertices, we give a short complete proof of the upper bound ⌊(n−γ+1)²/4⌋. Lean checks it, and that it is attained for γ≥2 and n≥5γ−4.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0018/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Koch and Narayan, arXiv:2511.01719v1, Conjecture 1](https://arxiv.org/abs/2511.01719v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 4, 2026-12-25**

- The page on earlier work said that the bound is attained exactly when n is at least 5γ−4. This rests on a formula by others whose proof we did not check. The paper said so, and this page now says it too.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The DOI that we gave for reference [10], a 2013 article by Gao and Hou, does not work. We removed the link and say so. Journal, volume and pages are unchanged.
- No theorem, proof or Lean file changed.

Earlier versions: [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v3/research/OAMD-2026-0018), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v2/research/OAMD-2026-0018), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v1/research/OAMD-2026-0018)
