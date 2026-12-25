# What is known and what is not claimed

**No discovery is claimed. This is a verified note.** The main bounds are proved and machine-checked. But a published bound for sums of Laplacian eigenvalues (Abiad, Fiol, Haemers and Perarnau 2014, Theorem 3.1) is often stronger than our inequality with two leaf counts. It is stronger for 3336 of the 5397 trees with diameter at least four and at most 14 vertices, and ours is stronger for the other 2061.
What the note offers is a bound that needs only the number of vertices and two leaf counts. Large subdivided stars come arbitrarily close to equality. We claim no equality for any tree.

We found no earlier statement of our bounds, and no published bound that is at least as strong for all trees covered here. Novelty is not established.
The search was made by AI systems on 18 and 25 December 2026 with web search, arXiv, Crossref and Zenodo. A second AI session searched independently with the aim of finding earlier work. Nobody with expertise in the field has been consulted.

Notation: $T$ is a tree with $n$ vertices and $\ell$ leaves, $d=2-\frac2n$, and $\varphi=\frac{\sqrt5-1}2$. $C$ is a connected set of $t$ vertices within distance two of every vertex, and $k$ is the number of vertices next to $C$ that have a neighbour at distance two from $C$.

## What the note contains

1. The extra term $\varphi(k-1)$ in $\frac12LE(T)\ge(1-\frac2n)\ell+1+\varphi(k-1)$, for $C$ without leaves. For every tree of diameter at least four one can choose $C$ so that $k=\ell'\ge2$, where $\ell'$ is the number of leaves of the tree that remains after all leaves are removed. The rest of this bound is known.
2. The bound in terms of size alone, $\frac12LE(T)\ge(\frac{1+\sqrt5}4-\frac1n)(n-t)+\frac{3-\sqrt5}2$ for $n\ge6$, and the proof that its additive term cannot be raised.
3. A Lean proof of these statements for finite trees.

This is a modest addition to known bounds, with a short proof by standard tools.

## Exact comparison with the published degree bound

For $C$ without leaves, our bound (1) minus the bound of Das and Mojallal is $\varphi(k-1)$.

| Case | Which is stronger |
|---|---|
| $k=0$ (for example stars) | the degree bound, by $\varphi\approx0.618$ |
| $k=1$ | equal |
| $k\ge2$ | ours, by $\varphi(k-1)$ |
| $C$ contains $j\ge1$ leaves of $T$ | the degree bound gains a further $j(1-\frac2n)$ |

For $C$ without leaves, the bound by size alone is weaker than the degree bound unless $k$ is larger than roughly $0.19(n-t)$.

## Closest prior work

| Source | What it has | Relation |
|---|---|---|
| [Das and Mojallal 2016, Theorem 5.3](https://journals.uwyo.edu/index.php/ela/article/download/1649/1649) | $LE\ge2+\sum\lvert\deg v-d\rvert$ for connected graphs | For trees this is $\frac12LE\ge(1-\frac2n)\ell+1$. See the exact comparison above. |
| [Abiad, Fiol, Haemers and Perarnau 2014, Theorem 3.1](https://arxiv.org/abs/1307.4670); for trees also Brouwer and Haemers | Lower bounds for sums of the largest Laplacian eigenvalues | For trees they give $\frac12LE\ge(1-\frac2n)(\ell+s)+1$, with $s$ the largest number of pairwise non-adjacent vertices that are neither leaves nor adjacent to a leaf. Stronger than ours when $(1-\frac2n)s>\varphi(\ell'-1)$, which holds for 3336 of the 5397 trees of diameter at least four with at most 14 vertices. Weaker for subdivided stars. |
| [Ganie, Rather and Pirzada, arXiv:2107.09162v1](https://arxiv.org/abs/2107.09162) | The same bound for trees (Theorem 3.2 and Corollary 3.3); path comparison for diameter four and for at most $\frac{9n}{25}-2$ non-leaves; in the proof of Theorem 4.2, the exact energy of the subdivided star, and lower bounds with the same factor $\sqrt5+1$ for two families of trees of diameter four | The extremal trees and their energy are therefore known, and they already show that no coefficient above $\frac{1+\sqrt5}4$ is possible. We claim no credit for that part. There is no bound for all trees in terms of a core. |
| [Gebendorfer 2026, manuscript](https://doi.org/10.5281/zenodo.22342611) | Computer-assisted proof that the path has the smallest Laplacian energy among trees of order $n$ | Gives roughly $\frac12LE\ge\frac{2n}\pi$ for all trees if correct. That is stronger than ours when the core is larger than about $0.21n$ and weaker for small cores. It contains our Corollary 4. We have not verified it, and we found no peer-reviewed version. A [later version](https://doi.org/10.5281/zenodo.23390573) of 15 October 2026 was not read. |
| [So, Robbiano, de Abreu and Gutman 2010](https://doi.org/10.1016/j.laa.2009.01.006) | The norm method that compares Laplacian energy, adjacency energy and degrees | Gives $LE\ge E$ for bipartite graphs, as reported by [Du, Li and Li](https://arxiv.org/abs/0906.4636). This is stronger than ours for paths and similar trees. Also gives $LE\ge\sum\lvert\deg v-d\rvert$ for bipartite graphs, as quoted in Das and Mojallal, (5.8). For trees that is the degree bound without the $+1$. The paper itself was not accessible to us. |
| [Eriksson, The second smallest Laplacian energy of a tree](https://airr.science/papers/ARR-2026-6AQ470AH088F7BDD/), 19 December 2026 | $LE(T)>LE(R_n)+\frac3{500}(\ell-3)$ for $n\ge13$ and $\ell\ge4$, where $R_n$ is the tree with the second smallest energy | The gain per leaf is far smaller than ours, but the base term is about $\frac{4n}\pi$. Stronger than ours for long, thin trees. We have not verified it. |
| [Fritscher, Hoppen, Rocha and Trevisan 2011](https://doi.org/10.1016/j.laa.2011.01.036) | The star has the largest Laplacian energy | An upper bound; no overlap. We know it through Ganie, Rather and Pirzada. |
| [Cardoso, Jacobs and Trevisan, arXiv:1609.04482](https://arxiv.org/abs/1609.04482); [Guo, Hu and Tang, arXiv:2610.06899](https://arxiv.org/abs/2610.06899) | Numbers of Laplacian eigenvalues below $1$, domination number, diameter | Related eigenvalue counts by similar methods. No energy bounds. |

## What is not new

The definition of the energy, the use of test functions or interlacing to count small eigenvalues, the spectrum and energy of the subdivided star, the leading constant as an upper limit, the degree bound, and the estimate $LE(P_n)\le2+\frac{4n}\pi$ are all known.
A specialist may well regard the bound as a modest observation, or know it in another form.

## Limits of the search

Several journal papers on bounds for Laplacian energy could only be seen as abstracts, among them Das, Mojallal and Gutman, *On Laplacian energy in terms of graph invariants*, and *On energy and Laplacian energy of bipartite graphs*.
Palacios, *Lower bounds for the Laplacian energy of bipartite graphs*, [doi:10.1016/j.dam.2017.12.030](https://doi.org/10.1016/j.dam.2017.12.030), was also not accessible. According to a search extract of its abstract, the bound there uses only a lower bound $\alpha$ on the largest eigenvalue: $LE\ge\max(2d,2(\alpha-d))$. A bound of that form cannot match ours on subdivided stars.
A bound in terms of another parameter, such as leaf layers, could imply ours without mentioning cores.
