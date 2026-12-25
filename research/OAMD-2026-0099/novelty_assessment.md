# What is known and what may be new

**Status.** Note. No discovery is claimed. We found no earlier proof of the bound 10/9, but the method is known and the proof is short. Novelty is not established.

## Closest earlier work

| Source | What it has |
|---|---|
| A. Deligkas, A. Filos-Ratsikas, A. A. Voudouris, [arXiv:2105.02712v1](https://arxiv.org/abs/2105.02712v1), [Games and Economic Behavior 139 (2023), 200–215](https://doi.org/10.1016/j.geb.2023.03.001) | The model. Table 1: for randomized rules the range (1, 2] in the general setting. For known preferences a rule with ratio 4/3 (Theorem 4.4) and the lower bound 4/3 for Random-Median rules only (Theorem 4.5). The method of two instances that differ by the move of one agent (Theorems 4.1 and 4.5) |
| J. Fang, Q. Fang, W. Liu, M. Li, [Autonomous Agents and Multi-Agent Systems 39 (2025), article 41](https://doi.org/10.1007/s10458-025-09722-8), accepted manuscript | The model with divided approval. A preliminary version by J. Fang and W. Liu appeared at AAMAS 2024 ([doi:10.65109/jccc4064](https://doi.org/10.65109/jccc4064)). Its abstract, the only part that we read, already states the lower bounds 1.043 and 1.2. For all randomized strategyproof rules: 24/23 for public wishes (Theorem 3.6), 6/5 for public positions and for the general setting (Theorems 4.4 and 5.6) |
| P. Kanellopoulos, A. A. Voudouris, [arXiv:2505.03391v1](https://arxiv.org/abs/2505.03391v1) | The first model with given candidate places only. For two facilities the best randomized ratio is 2, even for public wishes (lower bound: Theorem 3.2). At least 6/5 for public positions (Theorem 4.6). The proofs need the restriction to given places |
| Our study [OAMD-2026-0055](https://oamd-org.github.io/research/OAMD-2026-0055/) | A strategyproof rule with ratio 3/2 in the general setting of the first model. No lower bound for other rules |

The proof of Theorem 3.6 in the second paper uses only agents who want exactly one facility. So its bound also holds in the first model. It is also the nearest proof to ours: it takes an agent with the smallest expected utility, moves this agent, and uses that utility to bound the welfare.

**Not read:** the correction to the second paper, [doi:10.1007/s10458-026-09746-8](https://doi.org/10.1007/s10458-026-09746-8) (April 2026, volume 40, article 19). The
publisher's site was not available when we tried (error 503). The other records that we found give only the title, so we do not know what it corrects. We checked the proofs of Theorems 3.6 and 4.4 in the manuscript and found no error, so 24/23 and 6/5 should remain valid lower bounds. We cannot exclude that the correction states a larger bound for public wishes. If that bound were 10/9 or more, ours would not improve it. The proofs of our theorems use nothing from that paper.

## The contribution

- The lower bound 10/9 for every randomized strategyproof rule, in the general setting and for known preferences of the first model, and for public wishes in the second.
- The same bound in every metric space with distances at most 1 that contains two points at distance 1 and a midpoint of them.

In the second model with everything private the bound 6/5 of the manuscript is larger than ours, and we improve nothing.

## What remains open

The best ratio in both settings. 10/9 is not the best lower bound. A linear program with two agents of each kind at multiples of 1/10 gives a ratio above 1.1115. The review of the mathematics
of this study found this value and checked it in exact arithmetic. It has no written proof and is not checked in Lean (Section 8 of the paper).

## The search and its limits

On 25 December 2026 we did the following.

- We read the titles of the papers that Semantic Scholar lists as citing the first paper (33 entries) and the second paper (4 entries), and the abstract of one of them, arXiv:2608.22484. It is about distances as costs and several facilities that are all built.
- We searched Crossref (four queries) and DataCite (three queries) for facility location with strategyproof or truthful rules, and read the titles. DataCite includes arXiv and Zenodo.
- We searched GitHub issues and pull requests for the arXiv number, and the code of five collections of AI-generated mathematics for the word "strategyproof". One of them has a study on another facility problem.

Not possible: OpenAlex (its free daily budget was used up) and most GitHub code searches, among them those for the arXiv number and for four further collections (rate limit).
Not searched: MathSciNet, zbMATH, Google Scholar, and the search pages of arXiv and Zenodo, whose rules do not allow programs. M. Xu, M. Li, Q. Liu and Y. Zhou,
[doi:10.1007/s10878-026-01507-3](https://doi.org/10.1007/s10878-026-01507-3), cites the first paper. We have not read it. We have not contacted any authors.
