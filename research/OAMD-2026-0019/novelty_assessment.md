# What is known and what may be new

**Status.** Verified note. We do not claim a discovery. The question is our own, most of the answer carries over from OAMD-2026-0003, and parts of it follow from the earlier work listed below.
We found no earlier statement of the list of exceptional degrees or of Lemma 5. Novelty is not established.

**The question is our own.** No paper that we know asks it. It extends our study OAMD-2026-0003 from minimum degree two to every minimum
degree. A result on a question that nobody else has asked can be new without being important, and readers should weigh it accordingly.

## What belongs to others

- J. Cooper, D. N. Desai and A. Sahay, [arXiv:2401.10344v1](https://arxiv.org/abs/2401.10344v1), published in the
  [Electronic Journal of Linear Algebra 40 (2024), 697–713](https://doi.org/10.13001/ela.2024.8497), study which patterns have only connected (more generally,
  k-tight) saturated hosts. Our Lemma 2 extends the argument by which they prove Theorem 1.10 of the preprint, and refines an embedding in their Section 7.
  We read these parts of the preprint and did not open the journal version for this study.
- N. C. Behague, [Hypergraph saturation irregularities](https://arxiv.org/abs/1803.05799) (2018), proof of Theorem 3, part (b), joins equal complete blocks by one
  edge with prescribed numbers of vertices. Our first construction at order ds belongs to that family. The question there is a different one.
- E. O'Shea, [M-partitions](https://arxiv.org/abs/math/0311230) (2004), Algorithm 2.8 of the preprint, gives the numbers 1, 2, 4, …, 2^(d−2), r+1−2^(d−1) that we use for the joining edge.
- N. C. Behague, [PhD thesis](https://nb453.user.srcf.net/wp-content/uploads/2021/09/thesis.pdf) (2020), Proposition 1.9, gives disconnected saturated hosts for a single pattern made of r ≥ 3
  blocks and one edge that meets each block once. With blocks of order at least s this gives finite m(H) at every order h ≥ rs, for every D ≥ 2. This is our deduction. We found
  no statement there about the minimum degree of the pattern or the least order of a host.
- J. Guo, J. Wang, Z. Cai and H. Li, [arXiv:2212.09014v1](https://arxiv.org/abs/2212.09014v1), quote as Theorem 2.2 a theorem of X. Liu, J. Meng and Y. Tian ([Journal of Supercomputing 79 (2023)](https://doi.org/10.1007/s11227-023-05287-z), which we did not open). It gives
  degree conditions under which no single edge separates an r-graph, and Corollary 2.5 there is equivalent. They imply our bound h ≥ 2s, by the same degree count.
- Z. Tuza, [C4-saturated graphs of minimum size](http://dml.cz/dmlcz/701810) (1989), Proposition 2(b), implies that a connected graph without a bridge has only connected saturated hosts. The converse is
  Corollary 1.12 of the preprint of Cooper, Desai and Sahay. So the case r = 2 is a short consequence of known results.
- J. Bruno and E. O'Shea, [arXiv:1010.5485v2](https://arxiv.org/abs/1010.5485v2), Theorem 2.1, characterise partitions whose partial sums have only short gaps. The lists in our Lemma 5 give partitions of
  this kind. We did not find the bound of Lemma 5 there.

## What is already in OAMD-2026-0003

For r ≥ 4 and D = 2: the least order d(r+1), or one less when r is a power of two or one more, and the largest finite value
2h−2(r+1). Also the split test, the tree of bags, the counting argument and the first construction. This study reuses them with r+1 replaced by s.

## What we did not find elsewhere, and what is added for completeness

- The least order for r ≥ 4 and all D ≥ 3, and the largest finite m(H), which is 2h−2s in these cases.
- The complete list of degrees at which a vertex is saved. It is finite for each r. It is empty unless r is at least 4 and a power of two or one more.
- Lemma 5 on lists of numbers whose partial sums provide all types but one, with the exceptional case r = 16.
- The cases r = 3 and D = 1, which are short. The case r = 2 follows from known results.

A specialist who knows OAMD-2026-0003 would find the first item mostly routine. The second and third needed new arguments.

## The search and its limits

On 25 December 2026 we ran four web searches, for disconnected saturated hypergraphs and minimum degree, for work following Cooper, Desai and Sahay, for
blocks joined by one edge, and for lists of numbers whose partial sums miss one value. They led to work on saturation numbers with prescribed minimum degree of the
host, such as [arXiv:1407.6664](https://arxiv.org/abs/1407.6664), which we know only from the search results, and to nothing on our question. Our own searches through the
arXiv interface returned no results, at least in part because the service was limiting requests. A separate literature session then searched the web, arXiv, zbMATH, Crossref, OpenAlex and OEIS. It found the
thesis, the work on edge-connectivity, Tuza's proposition and the work on partitions with gaps listed above, and no statement of the exceptional degrees or of Lemma 5.
The session that led the study did not open these added sources, so their credits rest on the literature session's reading. That session could not open P. Dankelmann and
D. Meierling, "Maximally edge-connected hypergraphs" (Discrete Mathematics 339 (2016), 33–38), or Z. Tuza, "Extremal problems on saturated graphs and hypergraphs" (Ars Combinatoria 25B (1988), 105–113).
Nobody searched MathSciNet or Google Scholar, and we have not contacted anyone. Equivalent statements in other terminology may have been missed.
