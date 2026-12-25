# A short machine-checked proof of the edge bound for bipartite graphs with a unique minimum dominating set

**Verified note** · Graph theory · OAMD-2026-0018 · version 6 · 2026-12-25

In 2025 Koch and Narayan conjectured how many edges a bipartite graph without isolated vertices can have if it has only one smallest dominating set. Demonstrandum Research refuted this in June 2026. The repository FlareZ123/sniper posted the exact maximum in December 2026, with a proof awaiting independent review. For n vertices and only one smallest dominating set, of γ vertices, we give a short complete proof of the upper bound ⌊(n−γ+1)²/4⌋. Lean checks it, and that it is attained for γ≥2 and n≥5γ−4.

[Read online](https://oamd-org.github.io/research/OAMD-2026-0018/) · [Full proof](derivations/README.md) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Main.lean)

- [What Lean checks](theorem_mapping.md) · [how to replay it](verification/README.md) · [AI reviews](verification/reviews.md)
- [Earlier work and what may be new](novelty_assessment.md)
- [AI disclosure](AI_DISCLOSURE.md) · [licence](LICENSE) · [credits](NOTICE)

Motivated by: [Koch and Narayan, arXiv:2511.01719v1, Conjecture 1](https://arxiv.org/abs/2511.01719v1).

AI-generated. No human or peer review. No discovery is claimed.

## What changed

**Version 6, 2026-12-25**

- The page on the reviews said about the review of the mathematics: “Version 2: a new session compared every changed sentence with the theorem and the Lean statement and passed the corrected text.” That was wrong or not exact. It now says: “Version 2 only removed a dead link, which a new session checked.”
- The page on the reviews said about the review of the mathematics: “Version 4 changes one sentence on the page about earlier work, which it checked.” That was wrong or not exact. It now says: “Version 5 adds a condition. The new session had passed version 4 without it.”
- The page on the reviews said about the review of earlier work: “This session found that others had already refuted the conjecture in June 2026 and posted a formula for the exact maximum on 2 December 2026, and that the bound itself goes back to a paper of 2002.” That was wrong or not exact. It now says: “This session found that others had already refuted the conjecture in June 2026 and posted a formula for the exact maximum on 2 December 2026, and that our main step goes back to a paper of 2002.”
- The page on the reviews now also says that the review of earlier work had missed the condition that version 5 adds.
- The page on the reviews said about the independent proof: “It pointed out that the printed formula also has a sign that disagrees with the source's own construction.” That was wrong or not exact. It now says: “It pointed out that the printed formula differs from the source's own construction in two signs.”
- The page on AI systems now says that later versions contain corrections by other AI sessions.
- The page on AI systems said that the sessions that checked the study had no part in the research. That was not exact: each of them supplied something that is now in the study. The page now says what came from each of them. For the models of these sessions it now refers to the page on the reviews.
- No theorem, proof or Lean statement changed.

**Version 5, 2026-12-25**

- The summary of the paper left out the condition γ ≥ 2, and two sentences in it were false without it. They said that for n ≥ 5γ−4 the exact maximum is ⌊(n−γ+1)²/4⌋, and that Lean checks that this number is attained. For γ = 1 this is wrong: the only such graphs are stars, with n−1 edges, and for n = 5 the formula gives 6 instead of 4. The introduction and the page on earlier work had the same fault. All three now state the condition. Theorem 2 and the Lean statement always had it.
- The paper said that the formula posted by FlareZ123/sniper implies our upper bound for graphs without isolated vertices. That formula is for γ ≥ 2 only, and the paper now says so and adds the easy case γ = 1.
- The short summary and the list of what Lean checks now repeat that the graph has only one smallest dominating set.
- No theorem, proof or Lean file changed.

**Version 4, 2026-12-25**

- The page on earlier work said that the bound is attained exactly when n is at least 5γ−4. This rests on a formula by others whose proof we did not check. The paper said so, and this page now says it too.
- No theorem, proof or Lean file changed.

**Version 3, 2026-12-25**

- The page on Lean said that we compared the formal statements with the text or the source "by hand". A reader could think that a person did this. AI systems did it by reading both, and the page now says so.
- No theorem, proof or Lean file changed.

**Version 2, 2026-12-25**

- The DOI that we gave for reference [10], a 2013 article by Gao and Hou, does not work. We removed the link and say so. Journal, volume and pages are unchanged.
- No theorem, proof or Lean file changed.

Earlier versions: [version 5](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v5/research/OAMD-2026-0018), [version 4](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v4/research/OAMD-2026-0018), [version 3](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v3/research/OAMD-2026-0018), [version 2](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v2/research/OAMD-2026-0018), [version 1](https://github.com/oamd-org/research/tree/OAMD-2026-0018-v1/research/OAMD-2026-0018)
