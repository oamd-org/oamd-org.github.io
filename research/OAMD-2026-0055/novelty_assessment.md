# What is known and what may be new

**Status.** Candidate discovery. We found no earlier proof of the conjecture and no earlier answer to the question about p-RD. Novelty
is not established.

## The source

A. Deligkas, A. Filos-Ratsikas and A. A. Voudouris, *Heterogeneous facility location with limited resources*,
[arXiv:2105.02712v1](https://arxiv.org/abs/2105.02712v1) (6 May 2021, the only arXiv version on 25 December 2026),
[AAAI 2022](https://doi.org/10.1609/aaai.v36i5.20427), and [Games and Economic Behavior 139 (2023), 200–215](https://doi.org/10.1016/j.geb.2023.03.001).
We read the relevant sections of the preprint and Section 7 of the journal version. The conjecture and both questions are the same in the two texts.

| Item | Place in the preprint |
|---|---|
| Table of known ratios; randomized rules in the general setting: at most 2 | Table 1, page 2 |
| Random dictatorship, ties broken in favour of the better facility: ratio 3/2 when positions are public | Theorem 5.6, page 13 |
| That rule is not strategyproof in the general setting | Lemma 7.1, page 17 |
| p-RD has ratio at least 1.518 for every p | Lemma 7.2, page 17 |
| Question: the exact ratio of p-RD | page 18 |
| The proportional rule, said to be easily seen to be strategyproof; ratio 3/2 conjectured | Conjecture 7.3, page 18 |

## What belongs to others

- The model, the rules, the conjecture and the questions.
- The case in which nobody approves both facilities, including the worst proportions 3 : 1 : 1 : 1 (Theorem 5.6 of the source). This gives
  the lower bound 3/2 for every tie-breaking rule at once.
- The type of instance that is worst for p-RD (Lemma 7.2 of the source, with 15 : 10 where the best proportion is slightly different).
- Proposition 3, which the source calls easy. The remark on groups of agents in Section 8 is as easy, and we claim no novelty for it.
- That some strategyproof randomized rule has ratio 3/2 instead of 2 in the general setting. The source does not say this, but it follows in a few lines from its
  Theorem 5.6, for a rule that draws a random pair (agent, approved facility). Section 2 of the paper gives the argument. We do not claim it as a discovery.
- The idea of writing a distance as an average over thresholds. It is a standard tool.

## The candidate contribution

- The upper bound 3/2 for the proportional rule when some agents approve both facilities. With it the conjecture is a theorem.
- The exact ratio of p-RD for every p, and the best p.

The proofs use elementary algebra. An expert would find the method routine once the threshold step is made.

## What remains open

3/2 is optimal only among random dictatorships. The best ratio of all randomized strategyproof rules in the general setting remains open. This study
proves no lower bound for them. Our later study [OAMD-2026-0099](https://oamd-org.github.io/research/OAMD-2026-0099/) proves the lower bound 10/9.

The best earlier published lower bound that we found is 24/23, in Theorem 3.6 of Fang, Fang, Liu and Li (2025), for a related model. Its proof also holds here.
A preliminary version by J. Fang and W. Liu appeared at AAMAS 2024 ([doi:10.65109/jccc4064](https://doi.org/10.65109/jccc4064)). Its abstract, the only part that we read, already states the bound 1.043.

**Not read:** the correction to the paper of 2025, [doi:10.1007/s10458-026-09746-8](https://doi.org/10.1007/s10458-026-09746-8) (April 2026, volume 40, article 19). The publisher's site did not answer,
and the other records that we found give only the title, so we do not know what it corrects. We checked the proof of Theorem 3.6 in the accepted manuscript and found no error, so 24/23 should remain a valid lower bound.
We cannot exclude that the correction states a larger one. The theorems of this study use nothing from that paper.

## The search and its limits

On 25 December 2026 we searched the web, Zenodo and GitHub (code and issues, for the arXiv number, the title and the name of the rule) and read
the titles of the papers that Semantic Scholar lists as citing the source, about 30. We also read the titles on the publication page of one of the
authors. We found no proof and no announcement. We looked at two of the citing papers more closely:

- P. Kanellopoulos and A. A. Voudouris, [arXiv:2505.03391v1](https://arxiv.org/abs/2505.03391v1) (2025). Another model, in which the facility must be built at a
  given candidate place. We read the introduction and searched the full text. It does not mention the conjecture.
- J. Fang, Q. Fang, W. Liu and M. Li, [doi:10.1007/s10458-025-09722-8](https://doi.org/10.1007/s10458-025-09722-8) (2025). Another model, in which each agent divides one unit of
  approval. We searched the full text of the accepted manuscript. It does not mention the conjecture.

**Not read:** M. Xu, M. Li, Q. Liu and Y. Zhou, *Randomized strategyproof mechanisms for two-facility heterogeneous location games*,
Journal of Combinatorial Optimization 53 (2026), article 10, [doi:10.1007/s10878-026-01507-3](https://doi.org/10.1007/s10878-026-01507-3). It appeared on 8 December 2026 and cites the source.
We could not open it, nor its conference version (COCOA, LNCS 15434, pp. 77–87, [doi:10.1007/978-981-96-4445-2_7](https://doi.org/10.1007/978-981-96-4445-2_7)). A search
result describes it as a study of a different problem, in which both facilities are built on a discrete line. An automatic summary on Semantic Scholar speaks of cost, not welfare, and of ratios that seem to be
25/8, 2 and 3/2. This fits that other problem, for which the best deterministic ratio for the largest cost is 2 ([arXiv:2109.04234](https://arxiv.org/abs/2109.04234)), but we could not check it.

Some GitHub searches failed because of a rate limit. We did not search MathSciNet, zbMATH or Google Scholar. We have not contacted the authors, who
may know a proof by now.
