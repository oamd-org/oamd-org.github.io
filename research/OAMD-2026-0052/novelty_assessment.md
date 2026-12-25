# What is known and what may be new

**Status.** Verified note. We claim no discovery. We know no source that asks for the zero forcing number of powers of cylinders. The question is a natural continuation
of our study OAMD-2026-0024 and of the paper it starts from, and the proof extends the proof given there. We found no earlier statement of the result, but
novelty is not established.

## The starting point

A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker, [arXiv:2610.03892v1](https://arxiv.org/abs/2610.03892v1) (2 October 2026). Section 3 gives the zero forcing number for powers of paths
(Proposition 7) and cycles (Proposition 8) and conjectures it for rectangular grids (Conjecture 12). The words cylinder and torus do not occur in its source text.
OAMD-2026-0024 proves the corrected conjecture for grids and finds the number for all larger powers.

## What belongs to others

- Zero forcing and the bound through the kernel of a matrix come from the AIM Minimum Rank – Special Graphs Work Group,
  [Linear Algebra and its Applications 428 (2008), 1628–1648](https://doi.org/10.1016/j.laa.2007.10.009). We did not open this paper. We know it through the works below.
- **The cylinder itself, k = 1.** The value min(2b, ℓ) is quoted as Theorem 3.8 of that paper in [arXiv:2611.13244](https://arxiv.org/abs/2611.13244).
- **Powers of cycles, b = 1.** The value 2k for ℓ ≥ 2k+1 is Proposition 8 of arXiv:2610.03892v1. It was proved earlier by G. J. Chang and J. C.-H. Lin,
  [Minimum rank of powers of cycles and trees](https://www-math.nsysu.edu.tw/~chlin/Publications/Articles/GJpower.pdf), Theorem 3.2, together with the largest kernel dimension of real symmetric matrices.
- **Tori, k = 1.** K. F. Benson and others, [arXiv:1510.02421](https://arxiv.org/abs/1510.02421), Theorem 2.6. We prove nothing about tori ourselves.
- **Long circles.** Y. H. Kim, Y. Kim and B. Lee, [arXiv:2611.13244](https://arxiv.org/abs/2611.13244), prove that the zero forcing number of quotients of a periodic graph becomes constant
  once the period is large, under a condition on the infinite graph. They find the value 2m for the product of any connected graph on m vertices with a cycle of length at least max(2m, 3).
  They do not mention graph powers, but their Theorem 4.8 gives our value 2kb for ℓ ≥ 2bk²−k+1, and the same value for powers of tori in that range. Section 8 of the paper names the steps.
- **A counting bound.** The zero forcing number is at least the smallest number of outside neighbours of a set of m vertices, for each m. This is known, by way of the pathwidth
  ([arXiv:2508.18104](https://arxiv.org/abs/2508.18104), Lemma 4.20, and [arXiv:1101.0964](https://arxiv.org/abs/1101.0964), Theorem 2.2). In 1233 of 1759 computed cases this already gives our value.
  Section 8 of the paper lists the ranges. It misses the value for at least one k on every computed cylinder with b ≥ 4 and ℓ ≥ 6, and on some with b = 3.
- **From our own study OAMD-2026-0024.** The plan of the lower bound, the orthogonal polynomials on the path side (Lemma 2), the product Φ, and about 600 lines of the Lean file.

## What this note adds

- The value of Z for every power of every cylinder, with matching upper and lower bounds.
- Matrices on the cycle, built from roots of unity, that replace the cut-off polynomials used for grids. They include the case where ℓ is even and two
  vertices are exactly opposite, which needs a separate choice.
- The largest kernel dimension of a complex matrix with the same zeros, by a written proof. For real symmetric matrices we know the answer only in special cases, such as b = 1.

A specialist would find the upper bounds, the kernel argument and the lower bound in the ranges of the counting bound routine.

## The search and its limits

On 25 December 2026 we made three web searches and looked on GitHub, Zenodo, alphaXiv and isitsolved.com for zero forcing on powers of cylinders and tori. Nothing on these
powers appeared. On GitHub the source is mentioned in two issues of the project trureturing, both about its printed conjecture on grids. The last GitHub search was refused because of a request limit, and
a listing of recent arXiv papers on zero forcing returned no entries, so neither was completed. We did not use MathSciNet, zbMATH or Google Scholar, and we have not contacted any
authors. Work in other terminology, for example on circulant or banded matrices, may have been missed.
