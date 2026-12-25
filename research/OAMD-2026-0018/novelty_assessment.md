# What was known before this note

**Status.** Verified note. No discovery is claimed. The results in this note were public before it was
written. Its possible use is a short complete proof of the upper bound and a check in Lean.

## Earlier work, by date

| Date | Source | What it contains |
|---|---|---|
| 2002 | S. Ferneyhough, R. Haas, D. Hanson and G. MacGillivray, [Discrete Mathematics 245](https://doi.org/10.1016/S0012-365X%2801%2900046-2), Lemma 3.1 and Theorem 3.3 | The bound ⌊(n−γ+2)²/4⌋ for bipartite graphs with domination number γ ≥ 2, without uniqueness, and the argument that we use in the main case |
| 2003 | M. Fischermann, D. Rautenbach and L. Volkmann, [Discrete Mathematics 260](https://doi.org/10.1016/S0012-365X%2802%2900670-2) | The question and a conjecture for all graphs |
| 2004 | P. Dankelmann and coauthors, [Discrete Mathematics 281](https://doi.org/10.1016/j.disc.2003.07.010), Theorem 2 | Credits the bound of 2002 and names a graph that attains it |
| 2010 | M. Fraboni and N. Shank, [Australasian Journal of Combinatorics 46](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p091.pdf) | The conjecture for all graphs in the case γ = 2 |
| 2013 | Gao C. and Hou X., Journal of Shandong University (Natural Science) 48(8), 21–23, Theorem 3 and Remark 1 | States the bound without uniqueness, with sharp examples without isolated vertices |
| 3 November 2025 | G. Koch and D. Narayan, [arXiv:2511.01719v1](https://arxiv.org/abs/2511.01719v1) | The conjecture for bipartite graphs, proofs for γ = 2 and n = 3γ, a construction for all n ≥ 3γ |
| 13 June 2026 | Demonstrandum Research, [writeup](https://github.com/demonstrandum-research/artifacts/blob/94db9ed50d48a57aae5ccb72e6a95a2b8f8f39d3/problems/p2-factory/kills/koch-narayan/WRITEUP.md) | The refutation, for both readings of Φ, with graphs on 13 and more vertices, among them our example on 14 vertices. Verified cases for γ = 4, 5, 6 and a sketch for all γ ≥ 4 |
| 17 October 2026 | the-omega-institute/trureturing, [pull request 18452](https://github.com/the-omega-institute/trureturing/pull/18452) | A refutation checked in Lean, with a graph on 14 vertices with 28 edges |
| 29 November 2026 | lefttosolve2/open-math-agents, [pull request 51839](https://github.com/lefttosolve2/open-math-agents/pull/51839) | Another refutation checked in Lean |
| 2 December 2026 | FlareZ123/sniper, [pull request 1817](https://github.com/FlareZ123/sniper/pull/1817), [file](https://github.com/FlareZ123/sniper/blob/ef48f329d47a7fa610edb48a899a685f251c30d0/problems/unique-min-domination-edge-extremum/im-results/bipartite-exact-all-orders-agent37.md) | The exact maximum for all γ ≥ 2 and n ≥ 3γ, with a written proof. The file says that independent review is pending |
| 3 December 2026 | X. Wang, [doi:10.5281/zenodo.24793807](https://doi.org/10.5281/zenodo.24793807) | A preprint that reports a proof of the conjecture for all graphs. No bipartite result |
| 9 December 2026 | A comment in [issue 234306](https://github.com/lefttosolve2/open-math-agents/issues/234306) of open-math-agents | A second written proof of the exact maximum for γ = 3 |

## Claim by claim

- **The conjecture is false, for every γ ≥ 4.** The refutation is known since June 2026, with a sketch for
  all γ ≥ 4. A written proof for all γ ≥ 4 and n > 3γ is in
  [a second file](https://github.com/FlareZ123/sniper/blob/ef48f329d47a7fa610edb48a899a685f251c30d0/problems/unique-min-domination-edge-extremum/im-results/bipartite-counterexample-agent37.md)
  of FlareZ123/sniper, dated 2 December 2026.
- **The example with 14 vertices.** It is the same graph as in the writeup of June 2026.
- **The exact maximum ⌊(n−γ+1)²/4⌋ for γ ≥ 2 and n ≥ 5γ−4, and the case γ = 3.** Known since 2 December 2026,
  with a proof that awaits review. The formula given there covers all γ ≥ 2 and n ≥ 3γ, including the range
  3γ ≤ n < 5γ−4 that this note does not treat. If that formula is right, the bound of this note is attained,
  for γ ≥ 2 and graphs without isolated vertices, exactly when n ≥ 5γ−4. We compared the two formulas
  numerically.
- **The graphs that attain the bound.** Known, up to a small variation, from the writeup of June and the
  repository of December 2026. Without two of their vertices, some of them are already in the paper of 2013.
- **The general bipartite bound without uniqueness.** Known since 2002. Uniqueness lowers it from
  ⌊(n−γ+2)²/4⌋ to ⌊(n−γ+1)²/4⌋. The latter is false without uniqueness. The cycle with four vertices has
  n = 4, γ = 2 and four edges.
- **The main case of our proof.** This is the argument of 2002 with uniqueness added.
- **The exceptional case of our proof, and the Lean proof of the bound and of its attainment.** We did not
  find these elsewhere. An expert would expect such an argument to exist.

## What was read, and the limits of the search

The session that wrote this note opened the paper of Koch and Narayan, the paper of Fraboni and Shank, the
two files of June and December 2026, and the pages of the three pull requests. It read the
statements and the opening parts of the two files and did not check the long proof of December 2026.
A separate session of the same AI model made a literature check on 25 December 2026. It read copies of
the papers of 2002, 2004 and 2013 and found the refutations, the exact formula and the comment on γ = 3. We
rely on it for these papers and for that comment. It also read the chapter on extremal sizes in
[M. Fischermann's thesis](https://d-nb.info/964904160/34) of 2002, which treats general graphs only.

The text of the paper of 2003 was not available to either session. MathSciNet, zbMATH and Google Scholar
were not searched. The search services of arXiv and Semantic Scholar refused requests. GitHub was searched through issues and pull requests only. The authors of the
sources have not been contacted. Other earlier work may have been missed.
