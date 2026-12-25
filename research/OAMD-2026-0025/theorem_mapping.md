# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Eccentricity and the eccentricity matrix (Section 1) | [OAMD.Eccentricity.ecc](lean/Main.lean#L29) (line 29), [OAMD.Eccentricity.eccMatrix](lean/Main.lean#L32) (line 32) |
| The multiplicity, as a root of the characteristic polynomial (Section 1) | [OAMD.Eccentricity.mult](lean/Main.lean#L55) (line 55) |
| For the eccentricity matrix this equals the dimension of the eigenspace | [OAMD.Eccentricity.rootMultiplicity_charpoly](lean/Main.lean#L65) (line 65), [OAMD.Eccentricity.eccMatrix_symm](lean/Main.lean#L171) (line 171), [OAMD.Eccentricity.mult_eq_dimEig](lean/Main.lean#L175) (line 175) |
| The formal matrix is the only one with the properties stated in the source | [OAMD.Eccentricity.eq_eccMatrix](lean/Main.lean#L744) (line 744) |
| The rook's graph and its distances (Section 3) | [OAMD.Eccentricity.rook](lean/Main.lean#L477) (line 477), [OAMD.Eccentricity.rook_dist](lean/Main.lean#L489) (line 489), [OAMD.Eccentricity.rook_connected](lean/Main.lean#L486) (line 486) |
| The eigenvalue 2 has multiplicity at least m² on a board with m+1 rows, m ≥ 1 (Theorem 1, "at least"; the spectrum is known) | [OAMD.Eccentricity.rook_mult](lean/Main.lean#L756) (line 756) |
| The conjecture with one bound for all i is false (Section 2) | [OAMD.Eccentricity.conjecture_false](lean/Main.lean#L761) (line 761) |
| Distances add in a product of two connected graphs (Section 5, Step 1) | [OAMD.Eccentricity.dist_boxProd](lean/Main.lean#L468) (line 468) |
| The two factors (Section 5, Step 2) | [OAMD.Eccentricity.good_complete](lean/Main.lean#L572) (line 572), [OAMD.Eccentricity.good_bip](lean/Main.lean#L621) (line 621) |
| Multiplying by a complete graph (Section 5, Step 3) | [OAMD.Eccentricity.good_step](lean/Main.lean#L654) (line 654) |
| The two families (Section 5, Step 4) | [OAMD.Eccentricity.good_pow](lean/Main.lean#L706) (line 706), [OAMD.Eccentricity.good_pow'](lean/Main.lean#L711) (line 711) |
| Every integer except 0 and 1 (Theorem 2) | [OAMD.Eccentricity.every_integer](lean/Main.lean#L785) (line 785) |
| Sets with few values (Section 6, Step 1) | [OAMD.Eccentricity.card_zero](lean/Main.lean#L331) (line 331), [OAMD.Eccentricity.card_zero_two](lean/Main.lean#L341) (line 341), [OAMD.Eccentricity.card_zero_one_two](lean/Main.lean#L355) (line 355) |
| Balls (Section 6, Step 2) | [OAMD.Eccentricity.ball_mul](lean/Main.lean#L308) (line 308) |
| The bound n ≤ (i+1)⁴ (Theorem 3) | [OAMD.Eccentricity.order_bound](lean/Main.lean#L819) (line 819) |
| The conjecture with a bound for each fixed i is true (Section 2) | [OAMD.Eccentricity.conjecture_fixed](lean/Main.lean#L827) (line 827) |

## How to read the formal statements

- Graphs are simple graphs on a finite type. `mult G ξ` is the multiplicity of the real number `ξ`
  as a root of the characteristic polynomial of the eccentricity matrix. It is 0 if `ξ` is not an
  eigenvalue.
- `conjecture_false` denies that there is a number N such that, for every connected graph with
  n ≥ N vertices, every real ξ and every i with 1 ≤ i ≤ n − ⌈(n+1)/2⌉, the equation m(ξ) = n − i
  implies that ξ is −2, −1 or 0. This is Conjecture 1 of the source with one bound for all i.
- `conjecture_fixed` states that for each i there is such a number N. Here i need not lie in the range
  of the source, so the statement is slightly stronger than the conjecture with i fixed.
- Subtraction in n − i is subtraction of natural numbers, which gives 0 when i > n. In
  `conjecture_false` the range of i excludes this. In `conjecture_fixed` the number N is larger
  than i. `order_bound` uses n ≤ m(ξ) + i instead.
- `rook (m+1)` is the graph on a board with m+1 rows and m+1 columns. The board with 16 squares is
  the case m = 3.
- `lean/Audit.lean` restates the main results without any definition of this study, using only the
  distance and the characteristic polynomial from Mathlib, and derives them from the declarations
  above. It also checks that 3² = 9 equals the threshold ⌈17/2⌉ for 16 vertices.

## What Lean does not check

- That the formal statements match the wording of the source, and which reading was meant. AI systems compared them by reading both. No human has.
- That the multiplicity in Theorem 1 is exactly (m−1)², the other two eigenvalues of the rook's graph, and
  that no smaller square board is enough.
- The board with 3 rows and 5 columns (Section 3), the triangular graphs and the rule for diameter 2
  (Section 4), and Theorems 4 and 5 (Section 7). They are written proofs. The program `tests/check.py` computes the
  multiplicity in Theorem 4 for 13 ≤ n ≤ 40 and tests Theorem 5 on small graphs.
- The case a = 0 (paths) and the remark on eigenvalues that are not integers (Section 5).
- The remarks on the growth of i, on the exponents and on median eigenvalues.
- The theorems quoted from other papers in Section 9 and the counterexamples drawn from them.
- Novelty, credit and the text itself.
