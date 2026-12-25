# What is known and what may be new

**Status.** A verified note. We claim no discovery. We found no earlier answer to the "minimise" half of the question, but it follows from known facts by a short argument.
Novelty is not established.

## The source

J. Geneson, H. Lu and K. Worley, [Probabilistic metric dimension of graphs](https://arxiv.org/abs/2612.35538v1),
arXiv:2612.35538v1, 20 December 2026. On 25 December 2026 the arXiv listed only version 1.
Question 8.6 (page 30) asks which graphs of order n minimise and maximise the variance of the
random resolving time, for three versions: vertices, edges, and the mixed version.

## What was known before

- **From the source.** The splitting of the resolving time into independent waiting times (Section 3.4),
  the variances of paths, cycles and complete graphs (Corollary 3.6), the equality of the two versions
  for paths and cycles (Section 3.4), and the non-resolving sets of cycles (Proposition 4.5). The lower
  bound n/(n−1)² for graphs other than paths is one line from these formulas.
- **Graphs in which every two vertices resolve.** They are the paths and the odd cycles:
  [Garijo, González and Márquez](https://arxiv.org/abs/1309.0252v1), Theorem 2.5.
  [Jannesari and Omoomi](https://arxiv.org/abs/1103.3169v1) attribute the main case to Chartrand and
  Zhang (Congressus Numerantium 145, 2000), which we have not read. This is the equality case for odd n
  in the vertex version. So that part of Theorem 1 is a short combination of known facts, and an expert
  would find it routine.
- **Graphs of even order.** The proof of Proposition 3.5 of the paper by Garijo, González and Márquez contains a covering argument (Case 5). The paper states it for
  graphs of girth above five and maximum degree three, and uses it to bound the number of vertices. It does not count pairs that do not resolve. But the covering works at every vertex
  of degree at least three, and followed by a short count it gives at least (n+2)(n−4)/12 such pairs for a graph with n vertices. This is enough for all even n ≥ 6. For n = 4 the theorem on graphs in which
  every two vertices resolve is enough. So the even case of Theorem 1 is also a short combination of known facts. Our first literature check missed this. It used the statement of Proposition 3.5 but not its proof.
- **The maximum, for large n.** Blake Stone published a
  [manuscript](https://github.com/blakestone-x/math/tree/0502a6a4242b2a6d9bfda9443e1b007bc8535beb/Graph-Theory/Geneson-Lu-Worley-Q86-Maximal-Variance-Asymptotic-20261224)
  on 24 December 2026. It proves that the variance plus the mean is at most n² times the sum of 1/j² for
  j from 1 to n, that the maximum is (π²/6 + o(1))n² in all three versions, and that complete graphs and stars
  are not maximisers for large n. We reached these conclusions independently but later, and claim no
  credit for them. The manuscript says that the minimum is not determined there.
- **The variances in Lean.** The authors of the source keep a
  [Lean repository](https://github.com/Lst0621/prob_metric_dim_proof) that already contains the
  variances of paths, complete graphs and cycles. Its status page lists the extrema of the variance among
  the open questions.

## What this study adds

- **The answer for every order n ≥ 4, vertex version.** The path is the only minimiser for n = 4, 6, 8, 10, and the cycle for all other n. We found no earlier
  statement of it. The proof is a short combination of published facts with an estimate of the variance.
- **Theorem 3.** A connected graph with n vertices and a vertex of degree at least three has at least n−3 pairs
  of vertices that do not resolve it. For n ≥ 11 this follows from the published covering named above and a short count, which gives much more for large n. Only the cases n ≤ 10 need a further argument.
  Our proof is long. Another AI session, given only the statement, found a shorter elementary proof.
- **The edge version, for every n ≥ 4.** The proof is short, and its main step is known:
  [Kelenc, Tratnik and Yero](https://arxiv.org/abs/1602.00291v1), Proposition 24, with k = 2.
- **Lean proofs** of these statements, including the odd orders.
- Only as an addition to Stone's result: an explicit family of graphs, of orders 2^(r+1)+1 with r ≥ 22, whose
  variance exceeds that of the complete graph, with a Lean proof.

## The search and its limits

On 25 December 2026 two sessions searched independently: the arXiv page of the source, GitHub (code,
issues and repositories), Zenodo, and the web, for the paper, the question number, resolving sets with minimum variance,
randomly 2-dimensional graphs, and graphs of resolving number two and three. Nothing on the minimum of
the variance was found. The folders of Stone's repository that concern this paper were searched for the minimum as well. Its later changes, up to 03:36 UTC
on that day, do not mention this paper. The literature session could not use OpenAlex or Semantic Scholar, so it did not follow later citations of
the works above, and it made no separate web search for the edge version.
We could not open the thesis of K. Worley. Its abstract lists results on expectations and does not
mention the variance. We did not search MathSciNet, zbMATH or Google Scholar. The source is a few days
old, so other answers may exist that are not indexed yet. We have not contacted the authors.
