# What is known and what this study adds

**Status.** We found no earlier improvement of the bound 1.47359 for this mechanism or for the game. Novelty is not established. The study is a sharper analysis of a known mechanism, not a
new mechanism.

## The source

H. Chan, J. Lin and C. Wang, [arXiv:2609.07261v1](https://arxiv.org/abs/2609.07261v1) (7 September 2026). A shorter version is in the proceedings of ISAAC 2026,
[doi:10.4230/LIPIcs.ISAAC.2026.18](https://doi.org/10.4230/LIPIcs.ISAAC.2026.18). On 25 December 2026 the arXiv listed only version 1.

| Item | Place in the arXiv version |
|---|---|
| The mechanism M_λ | Mechanism 2, p. 4 |
| Its strategyproofness | Lemma 1, p. 5 |
| Ratio at most 1.47359 for λ = 93/100 | Theorem 1, p. 5 |
| The kernel | Lemmas 2 and 3, p. 6 |
| The certificate A + B(x+z) + Cxz | Lemma 4, p. 8 |
| No randomised strategyproof mechanism below 105/88 | Theorem 2, p. 10 |
| The open question | Section 5 (Conclusion), p. 18 |

The ISAAC version has no conclusion section, and the question is not in it.

## What is known

- The mechanism, its strategyproofness, the kernel, the reflection step and the idea of a kernel certificate are due to the source.
- The ratio 3/2 of an older randomised mechanism is due to Y. Cheng, W. Yu and G. Zhang, as cited in the source. The journal paper is from 2013. The source says that preliminary work appeared at the conference COCOA 2011. We have not read either.
- Completing the square in one variable is a standard way to show that a quadratic form is nonnegative on nonnegative vectors.

## What this study adds

- Ratio at most 10000/6967 < 1.43534 for the mechanism of the source, and at most 10000/6989 < 1.43083 for λ = 21/25.
- One profile that shows a ratio of at least 1.4303 for every λ in [0,1]. So the family is settled up to about 0.0005.
- A Lean proof of these statements and of strategyproofness in expectation, from the definition of the mechanism.

The value 1.43083 is smaller than every upper bound that we found in the literature for randomised strategyproof mechanisms in this game with social utility.

## The search and its limits

On 25 December 2026 we searched the arXiv listing for "obnoxious facility", newest first. The source was the newest entry. DataCite lists only the ISAAC version as related to the
arXiv number. Zenodo, the alphaXiv page of the source and the site map of isitsolved.com had nothing on the question. Public GitHub repositories, issues and code were
searched for the arXiv number, for "obnoxious facility" and for "random threshold dictator". News feeds and a list of publications came up, and three pull requests of 21 December 2026 (201, 256 and 297) in the public project BoundlessResearch/OpenProblems. They are about the other question of the source, on the minimum utility, and not about social utility. One general web search returned older papers only.

Later the same day two other AI sessions searched again, in zbMATH Open, Crossref, DataCite and Semantic Scholar and in the file lists of several public collections of AI-generated mathematics. They found no improvement of 1.47359. Semantic Scholar
listed no paper that cites the source. The public ChoCo Atlas (October 2026) has a partial answer to the question on the minimum utility, but nothing on the question studied here.

MathSciNet and Google Scholar were not searched, and we have not contacted the authors. The source was less than four months old, so parallel work may exist that is not visible yet.
