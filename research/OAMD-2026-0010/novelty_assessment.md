# What is known and what may be new

**Status.** Candidate discovery. We found no earlier disproof of the conjecture. Novelty is
not established.

## The source

J. Cooper, D. N. Desai and A. Sahay state the conjecture in
[arXiv:2401.10344v1](https://arxiv.org/abs/2401.10344v1) (18 January 2024) as Conjecture 1.11,
and in the [Electronic Journal of Linear Algebra 40 (2024), 697–713](https://doi.org/10.13001/ela.2024.8497)
as Conjecture 1.36. On 25 December 2026 the arXiv listed only version 1. We read the relevant
sections of both texts. The definitions, the conjecture and the partial results agree, with
different numbering:

| Item | Preprint | Journal |
|---|---|---|
| k-tight | Definition 1.4 | Definition 1.26 |
| k-bridge | Definition 1.5 | Definition 1.31 |
| k-tight family | Definition 1.6 | Definition 1.33 |
| No k-bridge implies k-tight family | Theorem 1.10 | Theorem 1.34 |
| The conjectured equivalence | Conjecture 1.11 | Conjecture 1.36 |
| The case of ordinary graphs | Corollary 1.12 | Corollary 1.37 |
| 1-bridges as plateaus | Remark 7.2 | Remark 7.3 |
| Partial converse for k-plateaued hypergraphs | Theorem 7.1 | Theorem 7.6 |

## What belongs to others

- The notion of k-tightness is due to V. Nikiforov,
  [Analytic methods for uniform hypergraphs](https://arxiv.org/abs/1308.1654) (2014).
- The definitions of k-bridge and k-tight family, the question, the conjecture and its forward
  direction are due to Cooper, Desai and Sahay. For ordinary graphs, connected patterns and k = 1 the forward
  direction is older: Z. Tuza, [C4-saturated graphs of minimum size](http://dml.cz/dmlcz/701810) (1989),
  Proposition 2(b).
- The main step of our proof, adding an edge with r−1 vertices on one side and pulling the
  division back to the forbidden hypergraph, is their proof of the forward direction. We only
  keep one more piece of information from it, the exact number r−1.
- The ten-vertex hypergraph itself appears in N. C. Behague,
  [Hypergraph saturation irregularities](https://arxiv.org/abs/1803.05799) (2018), proof of Theorem 3,
  as the member H_(2,2), with r = 4 and complete blocks of five vertices, of a family used for a
  different question. Our examples for k = 1 all
  belong to that family. We found no earlier statement about their saturated hosts being tight.

## The candidate contribution

- The proof that the ten-vertex hypergraph is a counterexample for r = 4 and k = 1.
- The counterexamples for every r ≥ 4 and 1 ≤ k ≤ r−2.
- The observation that the ten-vertex example does not fit the remark that a 1-bridge is a
  plateau with smallest part one.

The proofs are short. The result shows that the existence of a k-bridge alone does not decide the
question when r ≥ 4 and k ≤ r−2. A correct characterisation has to look at which splits occur among the bridges.

## The search and its limits

On 20 December 2026 an AI system searched the web and arXiv for the authors, the title, the
conjecture numbers and the terms k-tight, k-bridgeless, saturated and plateaued. On 25 December
2026 we repeated the search and looked at citations. OpenAlex listed four works that cite the
article. We searched the full text of two of them,
[arXiv:2507.13664](https://arxiv.org/abs/2507.13664) and
[arXiv:2408.03122](https://arxiv.org/abs/2408.03122), and found no mention of k-tight or
k-bridgeless hypergraphs. For the third, [doi:10.61208/pjo-2026-024](https://doi.org/10.61208/pjo-2026-024), we searched the
preprint [arXiv:2509.24354](https://arxiv.org/abs/2509.24354), with the same outcome. For the
fourth, [doi:10.1016/j.disc.2026.115594](https://doi.org/10.1016/j.disc.2026.115594), we saw only
the reference list. A web search found one more citing work,
[arXiv:2607.23560](https://arxiv.org/abs/2607.23560), again with no mention. We did not search
Google Scholar or MathSciNet.
We have not contacted the authors. Unindexed work, talks and results stated in other
terminology may have been missed.
