# What is known and why this is a note

**Status.** Verified note. We claim no discovery. Both questions of the source that we treat had been answered by others before us, in part or in general. We add cases and one complete statement for all orders. The arguments are elementary, the search was short, and novelty is not established.

## The source

B. Mourad and H. Abbas, "On the symmetric doubly stochastic matrices that are determined by their spectra", [arXiv:1310.1273v1](https://arxiv.org/abs/1310.1273v1) (2013), Section 5, page 10. The paper appeared with a longer title in
Linear and Multilinear Algebra 63 (2015), 869–881, [doi:10.1080/03081087.2014.903590](https://doi.org/10.1080/03081087.2014.903590). **We did not read the journal version.** The conjecture and the question may be worded differently there, or may have been changed.

## What is known

| Part of this study | Status |
|---|---|
| Conjecture 5.1 of the source is false | **Known.** M. J. Colbrook, [item IS-02 of OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/IS-02), 11 September 2026; [issue 21726 of the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/issues/21726), October 2026; H. Ma and W. Zhang, [Zenodo 24446056](https://zenodo.org/records/24446056), November 2026. All these examples are direct sums. The last two also contain the argument of our Step 5 |
| Theorem 1(a) for t = 1/n: irreducible, odd n ≥ 5 | **Known.** Z. He, "Spectral rigidity beyond extremal segments in symmetric stochastic matrices", 30 November 2026. The record was since removed from Zenodo; the [abstract is kept by DataCite](https://api.datacite.org/dois/10.5281/zenodo.24666286), and we read only the abstract. It also states the idea of our proof for odd orders. P. Graham's [page on trace thresholds](https://github.com/6/clank-lab/tree/main/results/stochastic-trace-thresholds) credits this result and names earlier work that contains the matrix |
| Theorem 1(a) for 0 < t < 1/n | No earlier source found. Close to the case t = 1/n, with the same proof |
| Theorem 1(b): even n ≥ 4, and with it order four | No earlier source found |
| The conjecture holds for n = 3 | Theorem 3.7 of the source |
| Question (1) of the source has a negative answer | **Known.** [Pull request 2](https://github.com/lean4human/L4H-20261211-223400-ECB8-SpectralDeterminationOfNormalizedRegularGraphAdjacency/pull/2) of a lean4human repository, 16 December 2026, with the cycle of six vertices and a proof in Lean. The example also contradicts Theorem 2.14 of the source (page 5), for blocks of size three |
| Theorem 2: complete multipartite graphs | The graphs are known to be DS ([Sason, Krupnik, Hamud and Berman, Theorem 4.21](https://arxiv.org/pdf/2412.20775v6#page=24), who say that this is equivalent to a theorem of Ma and Ren from 2010). We found no earlier source for the statement about the matrices. For the octahedron, a second matrix with the same spectrum was in print: half of the matrix in R. Reams, [Electron. J. Linear Algebra 9 (2002), 270–275](https://doi.org/10.13001/1081-3810.1089), Theorem 2.2, for n = 6. That paper does not speak of graphs |
| Theorem 3 | The positive cases in (a), and complete graphs and disjoint edges in (b), are in the source, page 10. The main step for the cycle of five vertices is known: five points on a circle that form a spherical 2-design are the corners of a regular pentagon ([Heineken, Morillas and Tarazaga, Theorem 7.3](https://arxiv.org/pdf/1904.00920v3#page=16), who take it from a paper of Hong from 1982). No earlier source found for the statement about the matrix of the five-cycle, for the negative cases in (a) or for six as the least number of vertices |
| Theorem 4 | The link between spherical 2-designs and projections with constant diagonal that send the vector with all entries 1 to 0 is standard. In the language of frames these are the balanced unit norm tight frames ([Heineken, Morillas and Tarazaga, Propositions 2.5, 3.5 and 4.4](https://arxiv.org/pdf/1904.00920v3)). The same paper describes unions of rotated triangles on page 16, as in our example of the octahedron and the hexagon. Special cases of the construction are in Reams (2002): regular n-gons for d = 2 (Theorem 2.2) and d = 1 for even n (Remark 2.4). One web search on frames found no statement about doubly stochastic matrices |

## What this note adds

- Irreducible counterexamples to Conjecture 5.1 in every even order from four on, and so one statement for every order n ≥ 4, checked in Lean. Order four is the least possible.
- For odd orders, an interval of examples instead of one, with all entries off the diagonal positive if t < 1/n.
- An infinite family of further counterexamples to question (1), and a description of all matrices with their spectra.

An expert would find these results routine.

## The search and its limits

On 25 December 2026 we searched GitHub for the arXiv number and the names of the authors (issues, repositories and, in part, code), Zenodo for the authors and the topic, and asked OpenAlex and Semantic Scholar for papers that cite the source. This first search missed the pull request on question (1) and the paper of He. A separate Claude session found both while this text was being written.
OpenAlex records one citing paper, which we could not identify that day because the daily limit was reached. It is the paper of Ma and Zhang. The GitHub code search for the names was refused. We did not use Google Scholar, MathSciNet or zbMATH.

For version 5 a GPT-6.3 Astra session searched again on 25 December 2026. It found the paper on balanced frames and the conflict with Theorem 2.14 of the source. It found no earlier irreducible counterexample of even order.
