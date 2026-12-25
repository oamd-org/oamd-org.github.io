# What is known and what may be new

**Status.** Verified note. No discovery is claimed. The refutation of the conjecture belongs to an earlier
project. The additions here are elementary counting, and an expert would find them routine.

## Known before

- **The conjecture.** Y. Li, L. Lu and R. Luo,
  [arXiv:2505.12035v1](https://arxiv.org/abs/2505.12035v1) (17 May 2025), Conjecture 7 on page 3 and the
  abstract. On 25 December 2026 the arXiv listed only version 1. We found no journal version.
- **The refutation.** The open-math-results project published it in its
  [GitHub repository](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/li-2505.12035-conj7)
  on 27 November 2026, with a
  [Lean proof](https://github.com/kolinhuang0427/open-math-results/blob/main/lean/OpenMath/Li250512035Conj7.lean), and as [iis:2611.00348](https://isitsolved.com/journal/5a37268e264a) on 28 November
  2026. It has an example with 6 vertices and 5 edges and the same example with 7 vertices as in our table. It also
  remarks that n + 2 in place of n + 1 fails too. The published review says that the
  failure comes from edge counting and that the report claims nothing for large n.
- **The obstruction.** Li, Lu and Luo use the same edge count for a hypergraph with 5 vertices and 4 edges,
  which they take from L. Lu and Z. Wang,
  [On Hamiltonian Berge cycles in [3]-uniform hypergraphs](https://doi.org/10.1016/j.disc.2021.112462).

## Added here

- Examples with 8 and 9 vertices.
- For n ≥ 10 the degree condition forces at least n edges if every edge has at most three vertices. So, for such
  hypergraphs and among n ≥ 6, the obstruction occurs exactly for n = 6, 7, 8 and 9.
- A smaller point: an example with 6 vertices and 4 edges instead of 5.

We found no earlier source for these. Novelty is not established. The conjecture stays open for n ≥ 10.

## The search and its limits

On 25 December 2026 two searches, one of them made separately from the research, covered the web, the
arXiv, GitHub code and issues, Zenodo, Crossref and isitsolved.com, for the arXiv number, the title and the
subject. One citing paper came up, [arXiv:2610.41577](https://arxiv.org/abs/2610.41577). It cites the
theorem and does not discuss the conjecture. A related paper by J. Zhou and J. Cai (Discrete Mathematics 349
(2026), 115276) was not read. Google Scholar, MathSciNet and zbMATH were not searched. We have not contacted
the authors or the project.
