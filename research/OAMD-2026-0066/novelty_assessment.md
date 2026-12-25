# What is known and what this study adds

**Status.** A verified note. We claim no discovery. We found no earlier statement of the formula, but its main step is known. Novelty is not established. The proof is short, and a specialist may find it routine.

## The source

H. Li, Y. Zhao and Y. Li define the constants in [arXiv:2611.29266v1](https://arxiv.org/abs/2611.29266v1) (22 November 2026). On 25 December 2026 the arXiv
listed only version 1.

| Item | Place in the source |
|---|---|
| Bounds for the lower constant of ℓ₁ⁿ, n ≥ 2 | Corollary 7.5, formulas (7.5a) and (7.5b), p. 20 |
| Upper constant of ℓ₁ⁿ, n ≥ 2 | Proposition 7.1 |
| Upper constant of ℓ∞ⁿ | Theorem 7.3 |
| Open problems | Section 11 |

**The source does not pose this problem.** It proves the two bounds of Corollary 7.5 and moves on. The exact value for ℓ₁ⁿ is not on its list of open problems, and none of the four problems
on that list is answered here.

## What is known

- The constants and the two bounds are due to Li, Zhao and Li. For n = 2 the extremal pair is the one that gives their upper bound. For every n ≥ 2 the same pair, up to the order of the coordinates, is in their proof of Theorem 7.3, where it attains the upper constant of ℓ∞ⁿ.
- The value 1/2 + 1/π for n = 2 is in our earlier study [OAMD-2026-0034](https://oamd-org.github.io/research/OAMD-2026-0034/), which treats all norms ℓₚ in two dimensions. That study
  does not determine the value for n ≥ 3, and its present version refers to this one. It also prints the quotients of the pairs used here for n = 2, 3, 4, 8 and 20, without a claim that they are smallest.
- The limit 8/π² is a known lower bound for every n. It follows from Theorem 5 of M. Pavlović,
  [Uniform c-convexity of Lᵖ, 0 < p ≤ 1](http://elib.mi.sanu.ac.rs/files/journals/publ/63/n057p117.pdf) (1988), as explained in OAMD-2026-0034.
- The statement on polygons in Section 4 is known for segments of equal length: for n = 2 and 3 by J. Linhart, Über die Varianz der Breite von Zonotopen, Beiträge zur Algebra und Geometrie 27 (1988), 55–62, theorem on p. 58, and for every n as a short
  consequence of Theorem 1.2 of H. Cohn and A. Kumar, [Universally optimal distribution of points on spheres](https://arxiv.org/abs/math/0607446) (2007). For segments of different lengths Linhart stated it as a conjecture (p. 61), in every dimension and for the
  zonotopes that the paper calls regular. In the plane these are the square and the regular hexagon. For every n and all lengths the polygon statement follows from Theorem 7.1 and Corollary 7.5 of S. V. Borodachov, P. G. Boyvalenkov, P. D. Dragnev, D. P. Hardin, E. B. Saff and M. M. Stoyanova,
  [Bounds on energy and potentials of discrete measures on the sphere](https://arxiv.org/abs/2412.07442) (2024; Expo. Math. 44 (2026), 125712). Together with Step 1 of our proof it also gives the value of the constant, and its conditions for equality give a large part of the description of the pairs that attain it.

## What this study adds

- The exact value of the lower constant of complex ℓ₁ⁿ for every n, checked in Lean.
- The description of all pairs that attain it, for n ≥ 2. This part is written only.
- A direct proof of the polygon statement for segments of different lengths, which is not new as a result.

## The search and its limits

On 25 December 2026 we searched public GitHub repositories (issues, pull requests and code), Zenodo, DataCite, the arXiv listing, the alphaXiv page of the source and
isitsolved.com for the source and its number, for circular von Neumann–Jordan constants, and in some of these places for polygons, zonogons and Steinhaus cotype constants. The only related item was a paper by
H. Ma and W. Zhang ([doi:10.5281/zenodo.25474476](https://doi.org/10.5281/zenodo.25474476)) and its forerunners on GitHub. They concern problem (4) of the source, which is about finitely many rotations in ℓ∞ⁿ.

A second search the same day used the zbMATH and Crossref interfaces and four web searches. It found the paper of Linhart. The paper of Borodachov and others was found only later, in the review of another study. Some GitHub queries were refused. We did not search MathSciNet or Google Scholar, and we have not contacted the authors. The
source was one month old, so parallel work may exist that is not visible yet.
