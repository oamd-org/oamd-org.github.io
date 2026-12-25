# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The random direction x (Section 1) | [OAMD.Linhart.IsUniform](lean/Main.lean#L226) (line 226) |
| Such a random direction exists for every d ≥ 1 | [OAMD.Linhart.exists_uniform](lean/Main.lean#L842) (line 842) |
| The zonotope, its width and the variance (Section 1) | [OAMD.Linhart.zonotope](lean/Main.lean#L438) (line 438), [OAMD.Linhart.width](lean/Main.lean#L442) (line 442), [OAMD.Linhart.variance](lean/Main.lean#L446) (line 446) |
| The formula b(x) = Σ abs(uᵢ·x) | [OAMD.Linhart.width_zonotope](lean/Main.lean#L456) (line 456) |
| The mean width is a positive constant times the sum of the lengths | [OAMD.Linhart.mean_width](lean/Main.lean#L798) (line 798) |
| Regular zonotopes (Section 1) | [OAMD.Linhart.Regular](lean/Main.lean#L451) (line 451) |
| The function f, written as h(ρ) = f(ρ²) | [OAMD.Linhart.h](lean/Main.lean#L31) (line 31) |
| Step 1, the integral over an angle | [OAMD.Linhart.int_half](lean/Main.lean#L56) (line 56), [OAMD.Linhart.int_pi](lean/Main.lean#L82) (line 82), [OAMD.Linhart.plane](lean/Main.lean#L90) (line 90) |
| Step 1, averaging over a plane | [OAMD.Linhart.IsUniform.plane_avg](lean/Main.lean#L290) (line 290) |
| Step 1, two segments of any length | [OAMD.Linhart.IsUniform.pair](lean/Main.lean#L385) (line 385) |
| Formula (1) | [OAMD.Linhart.Q](lean/Main.lean#L496) (line 496), [OAMD.Linhart.IsUniform.mean_square](lean/Main.lean#L499) (line 499) |
| Step 2, the tangent inequality with its case of equality | [OAMD.Linhart.tangent_c](lean/Main.lean#L152) (line 152), [OAMD.Linhart.tangent](lean/Main.lean#L198) (line 198) |
| Step 3, directions, as an exact sum of squares | [OAMD.Linhart.fr](lean/Main.lean#L528) (line 528), [OAMD.Linhart.fr_trace](lean/Main.lean#L534) (line 534), [OAMD.Linhart.fr_sq](lean/Main.lean#L543) (line 543), [OAMD.Linhart.fr_dev](lean/Main.lean#L562) (line 562) |
| Step 4, lengths, as an exact sum of squares | [OAMD.Linhart.len_dev](lean/Main.lean#L574) (line 574) |
| The number σ, and 0 ≤ σ < 1 | [OAMD.Linhart.R](lean/Main.lean#L584) (line 584), [OAMD.Linhart.R_nonneg](lean/Main.lean#L586) (line 586), [OAMD.Linhart.R_lt_one](lean/Main.lean#L591) (line 591) |
| Step 5, the bound with its exact defect | [OAMD.Linhart.energy](lean/Main.lean#L603) (line 603) |
| Step 6, regular systems: n ≥ d, the frame matrix and the common angle | [OAMD.Linhart.Regular.count](lean/Main.lean#L668) (line 668) |
| Steps 5 and 6 together | [OAMD.Linhart.K](lean/Main.lean#L718) (line 718), [OAMD.Linhart.energy_bound](lean/Main.lean#L720) (line 720) |
| **Theorem, parts (a) and (b)** | [OAMD.Linhart.mean_square_bound](lean/Main.lean#L785) (line 785) |
| **Corollary** with equal sums of lengths | [OAMD.Linhart.linhart](lean/Main.lean#L808) (line 808) |
| **Corollary (Linhart's conjecture, with uniqueness)** with equal mean widths | [OAMD.Linhart.linhart_mean_width](lean/Main.lean#L831) (line 831) |
| The edges of the cube in dimension d form a regular system | [OAMD.Linhart.regular_cube](lean/Main.lean#L872) (line 872) |

## How to read the formal statements

- Space is Mathlib's `EuclideanSpace ℝ (Fin d)`. The vectors are a function from `Fin n`. They may be zero or parallel.
- `IsUniform μ` says that μ is a probability measure, that almost every point has norm 1, and that μ does not change under any linear isometry. The theorems hold for
  every such μ, and `exists_uniform` proves that there is one: the direction of a random point of the unit ball.
- `width K x` is the supremum minus the infimum of y·x over y in K. It is the width for unit vectors x, and only these matter.
- `Regular u` has three conditions: one positive length for all vectors, Σᵢ uᵢₖuᵢₗ = c if k = l and 0 otherwise, and one value of abs(uᵢ·uⱼ) for all i ≠ j. With equal lengths the
  last condition says that the lines enclose equal angles.
- `linhart` and `linhart_mean_width` need d ≥ 2, a regular system u of n vectors, and a second system v of n vectors in the same space. In `linhart` the two systems have the same sum of lengths, in `linhart_mean_width` the same mean width.
  They say that the variance for u is at most the variance for v, and that the two are equal exactly if v is regular. That n ≥ d for n > 0 is proved and not assumed.
- `mean_square_bound` needs n ≥ d ≥ 2 and a positive sum of lengths. In Lean the bound is 2/(πd)·(S²·K), where K = (1 − 1/n)·h(√σ) + π/2/n.
- `lean/Audit.lean` restates the theorem, the corollary and the existence of the measure without definitions of this study. It also proves that the three directions of the regular hexagon
  form a regular system, so that the case n > d is not empty, and prints the axioms used.

## What Lean does not check

- That the uniform distribution on the sphere is the only measure with the properties in `IsUniform`. This is a standard fact.
- Section 5, the way from Theorem 7.1 of Borodachov and others to the conjecture.
- The numbers in Section 3, the regular systems from the diagonals of the cube and of the icosahedron, and the remark on lines in the plane. The program `tests/check.py` recomputes the numbers and
  checks these two systems numerically.
- That the formal definitions match those of Linhart. AI systems compared them. No human has.
- Credit, novelty and the text itself.
