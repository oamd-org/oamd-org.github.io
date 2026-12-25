# What is known and what may be new

**Status.** Verified note. No discovery is claimed. The arguments are a double count and a standard use of finite projective planes. An expert would find them routine.

## Known before

- **The question.** Y. Li, L. Lu and R. Luo, [arXiv:2505.12035v1](https://arxiv.org/abs/2505.12035v1) (17 May 2025), Question 30 on page 13. They prove the case r = 3 with the additive constant 65.
- **The obstruction and the order r².** Their Construction 31 has fewer than n edges and all pairs adjacent. With k = r and r even it has r²/2 vertices. The paper itself only writes that
  n₀ has to grow faster than r. Earlier L. Lu and Z. Wang, [arXiv:1901.06042](https://arxiv.org/abs/1901.06042), used a hypergraph with 5 vertices and 4 edges in the same way.
- **The case r = 3, d = 1.** OAMD study [OAMD-2026-0035](https://oamd-org.github.io/research/OAMD-2026-0035/).
- **Upper bounds of order r² for two stronger conditions.** Lu and Wang explain (Theorem 1 there) that a theorem of Albert, Frieze and Reed gives the cycle when all pairs are adjacent and n is large. Li, Lu and Luo quote a
  theorem of Coulson and Perarnau (Theorem 3 there) for shadow degrees at least n/2. We know both theorems only through these two papers.
- **Coverings of all pairs by few blocks, and with them Theorem 3 in substance.** This is an old subject. Gordon, Kuperberg and Patashnik, [New constructions for covering designs](https://arxiv.org/abs/math/9502238), list the
  standard constructions, among them the replacement of every point by the same number of copies (Section 6.1), and give tables. The abstract of Füredi's
  [Covering pairs by q² + q + 1 sets](https://doi.org/10.1016/0097-3165(90)90034-T) (1990) says that the paper determines the largest set whose pairs can be covered by q² + q + 1 sets of size k, if there is a projective plane of order q.
  This largest set has at least as many points as ours for k = q + 2 and k = q + 3. We know the abstract only from a quotation in a web search result. We could not open the paper.
- **The rounding in the proof of Theorem 1.** That a vertex with d(v) neighbours lies in at least d(v)/(r−1) edges, rounded up, is the argument of the Schönheim bound for coverings. It is explained on page 1 of D. Horsley,
  [Generalising Fisher's inequality to coverings and packings](https://arxiv.org/abs/1409.0485).

## Added here

- For every r and 0 ≤ d ≤ 2r − 3 the condition forces at least n edges as soon as n > (r−1)(2r−1) − d. For r = 3 and d = 0, 1 this is exact.
- If r − 3 is a prime power and 0 ≤ d ≤ 2r − 7, there are examples with fewer than n edges for n = 2(r−2)² − d.
- So for fixed d the obstruction by the number of edges ends at (2 + o(1))r² vertices. In Question 30 the constant in the lower bound for n₀(r) rises from 1/2 to 1 for every d₀, and to 2 for 0 ≤ d₀ ≤ r − 2.
  The step to 1 only applies coverings of a known kind.

We found no earlier source for these statements about the degree condition. Novelty is not established. Question 30 stays open.

## The search and its limits

On 25 December 2026 we searched Crossref and DataCite for Berge cycles with Ore-type conditions and for coverings of pairs by few sets, GitHub code for the arXiv number of the source, GitHub issues and pull requests for the subject, and the
text of the papers on Berge cycles that were collected for study OAMD-2026-0035. The code search found the known refutation of a conjecture for r = 3 and nothing on Question 30.

On the same day the session that checked the citations made a second search: Crossref, DataCite (also for Zenodo), zbMATH Open, GitHub code, issues and pull requests, isitsolved.com, the alphaXiv page of the source, evidencepress.org,
mathdiscoveries.org and copies of several public collections of AI results. It found no answer to Question 30 and no earlier source for Theorems 1 and 2.

We know one paper that cites the source, [arXiv:2610.41577](https://arxiv.org/abs/2610.41577). It does not discuss Question 30. OpenAlex and Semantic Scholar refused our requests for the citing papers (rate limits), so there may be others.
MathSciNet and Google Scholar were not searched. We have not contacted the authors.
