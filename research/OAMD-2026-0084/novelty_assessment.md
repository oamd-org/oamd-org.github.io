# What is known and what this note adds

**Status.** A verified note. We claim no discovery. Linhart's conjecture follows from a published theorem, and our proof uses the same steps as the proof of that theorem.

## The source of the question

J. Linhart, *Über die Varianz der Breite von Zonotopen*, Beiträge zur Algebra und Geometrie 27 (1988), 55–62, Zbl 0678.52003. We read all pages in the [scan](https://gdz.sub.uni-goettingen.de/id/PPN301416052_0027).

| Item | Place |
|---|---|
| Definition of regular zonotopes | p. 56 |
| Lemma on angles, probably due to Sidelnikov according to Linhart | p. 57 |
| Theorem: in each dimension, regular zonotopes are best among zonotopes with n segments of the same length | p. 58 |
| The mean of a product for two segments, and its convexity | pp. 59–60 |
| For equal lengths: a lower bound for the variance for all n ≥ d, reached only by regular zonotopes | p. 60 |
| Conjecture: the same for different lengths and equal mean width | p. 61 |

## The theorem that settles it

S. V. Borodachov, P. G. Boyvalenkov, P. D. Dragnev, D. P. Hardin, E. B. Saff and M. M. Stoyanova, *Bounds on energy and potentials of discrete measures on the sphere*,
[arXiv:2412.07442v1](https://arxiv.org/abs/2412.07442v1) (10 December 2024), Expositiones Mathematicae 44 (2026), 125712. We read Section 7 of the preprint.

- Theorem 7.1 (p. 10) bounds from below the energy of every probability measure on the sphere for which two independent random points are equal or opposite with at least a given probability, and describes equality. With the function f of our Section 2 it gives the conjecture with uniqueness, for all lengths and
  also for parallel segments and segments of length zero. Corollary 7.5 (p. 13) is the version for n distinct points.
- The proof (pp. 11–12) uses a polynomial that touches f and the separate treatment of equal and opposite points. The step Σwᵢ² ≥ 1/n is in the proof of Theorem 7.4 (p. 13). For n > d these are the steps of our Section 4.
- The paper does not mention Linhart or zonotopes.

We learned of this paper from a separate AI session that reviewed our first write-up. The first write-up wrongly called the case of different lengths new.

## Other earlier work

- H. Cohn and A. Kumar, [Universally optimal distribution of points on spheres](https://arxiv.org/abs/math/0607446) (2007), Theorem 8.2: the case of equal lengths and different lines, for sharp configurations in projective spaces.
- [OAMD-2026-0066](https://oamd-org.github.io/research/OAMD-2026-0066/): the case of the plane, for every n. That statement also follows from the paper of Borodachov and others.

## What this note adds

- The link between Linhart's question and the theorem. We have not seen it stated elsewhere.
- A self-contained proof of two pages.
- A formal proof in Lean, with uniqueness.

An expert would find all of this routine.

## The search and its limits

On 25 December 2026 we searched zbMATH, Crossref, the arXiv, Zenodo, isitsolved.com and the issues on GitHub for the paper of Linhart and for the variance of the width of zonotopes, and made one web search. We found no later paper that
mentions the conjecture. A separate session searched again and found the theorem above. It also went through the reference lists that zbMATH and Crossref hold for several thousand papers on zonotopes and related topics. One later text cites the paper of Linhart:
A. Florian, *Extremum problems for convex discs and polyhedra*, Handbook of Convex Geometry (1993), 177–221, [doi:10.1016/B978-0-444-89596-7.50011-0](https://doi.org/10.1016/B978-0-444-89596-7.50011-0). We could not read it, so we do not know what it says about the conjecture.
We had no access to a full citation index, MathSciNet or Google Scholar. We have not contacted the authors. A direct answer to Linhart's question may exist
that we did not find.
