# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The permanent (Section 2) | [OAMD.RowFactor.per](lean/Main.lean#L442) (line 442) |
| Row factor: nonnegative, symmetric, unchanged by a zero coordinate, bound in every dimension (Section 2) | [OAMD.RowFactor.IsRowFactor](lean/Main.lean#L446) (line 446) |
| The function Λ as an average over all orders (Section 2) | [OAMD.RowFactor.Lam](lean/Main.lean#L454) (line 454) |
| The function R, as the exponential of a supremum (Section 2) | [OAMD.RowFactor.values](lean/Main.lean#L459) (line 459), [OAMD.RowFactor.RR](lean/Main.lean#L464) (line 464) |
| The supremum is over a set that is bounded above | [OAMD.RowFactor.Lam_le](lean/Main.lean#L466) (line 466), [OAMD.RowFactor.values_bddAbove](lean/Main.lean#L497) (line 497) |
| The new row factor of Theorem 1 (Section 4) | [OAMD.RowFactor.IsArr](lean/Main.lean#L567) (line 567), [OAMD.RowFactor.NN](lean/Main.lean#L573) (line 573) |
| Expansion of the permanent of a submatrix along a row (used in Section 4) | [OAMD.RowFactor.P](lean/Main.lean#L42) (line 42), [OAMD.RowFactor.P_expand](lean/Main.lean#L60) (line 60), [OAMD.RowFactor.P_univ](lean/Main.lean#L149) (line 149) |
| Section 4, Step 3: Q(U) does not decrease when a row is added | [OAMD.RowFactor.Q](lean/Main.lean#L211) (line 211), [OAMD.RowFactor.Q_erase_le](lean/Main.lean#L213) (line 213) |
| Section 4, Step 4 | [OAMD.RowFactor.offdiag](lean/Main.lean#L239) (line 239) |
| Section 4, Step 5 | [OAMD.RowFactor.diag](lean/Main.lean#L280) (line 280), [OAMD.RowFactor.Q_le](lean/Main.lean#L335) (line 335) |
| The Claim of Section 4, Step 1, with the easy cases of Step 2 | [OAMD.RowFactor.P_le](lean/Main.lean#L353) (line 353) |
| The reduction in Section 4, Step 1: rows of other kinds | [OAMD.RowFactor.P_mixed](lean/Main.lean#L412) (line 412) |
| The new function is a row factor, for 0 < t ≤ 1/4 | [OAMD.RowFactor.NN_isRowFactor](lean/Main.lean#L610) (line 610) |
| The bound per A ≤ Gⁿ for matrices whose rows are rearrangements of (1,t,t) with zeros, for 0 < t ≤ 1/4 (Sections 4 and 7) | [OAMD.RowFactor.per_le](lean/Main.lean#L694) (line 694) |
| Section 4, Step 6: the lower bound for R(1,t,t) | [OAMD.RowFactor.Lam_three](lean/Main.lean#L507) (line 507), [OAMD.RowFactor.RR_lower](lean/Main.lean#L527) (line 527) |
| **Theorem 1**: for 0 < t ≤ 1/20 some row factor has the stated value at (1,t,t), and it is smaller than R(1,t,t) | [OAMD.RowFactor.not_minimal](lean/Main.lean#L652) (line 652) |
| **Theorem 2**: every row factor is at least R at (a,b), for a, b > 0 | [OAMD.RowFactor.Lam_two](lean/Main.lean#L712) (line 712), [OAMD.RowFactor.gibbs](lean/Main.lean#L723) (line 723), [OAMD.RowFactor.minimal_two](lean/Main.lean#L738) (line 738) |

## How to read the formal statements

- A vector of length n is a function `Fin n → ℝ`, and a matrix is a function `Fin n → Fin n → ℝ` whose first argument is the row. `![1, t, t]` is the vector (1,t,t).
- A row factor is a function `N` that takes a length n and a vector of this length. `IsRowFactor N` asks for four properties. `N` is nonnegative on nonnegative vectors. It does not change when the coordinates are permuted, or when a coordinate 0 is added at the end. The permanent of every nonnegative square matrix is at most the product of the values of `N` at the rows. Symmetry and the rule about zeros are required for all real vectors. This only makes Theorem 1 stronger. In Theorem 2 it is a slightly stronger hypothesis than in the text, but a function given on nonnegative vectors can be continued by 0, so nothing is lost.
- In `Lam`, `π j` is the position of coordinate j in the order π. The inner sum runs over all k with position at least that of j. A term with p_j = 0 is 0, because its factor p_j is 0.
- `RR a` is the exponential of the supremum of `values a`. The set is bounded above (`values_bddAbove`). For the vectors of Theorems 1 and 2 it is not empty; the proofs exhibit an element.
- `lean/Audit.lean` states Theorem 1 (`audit_not_minimal`), Theorem 2 (`audit_minimal_two`) and the bound for the matrices (`audit_per_le`) again, without the definitions of `Main.lean`.

## What Lean does not check

- **Theorem 3, with all its parts**: Lemmas 1 to 3, the "only if" half for vectors with three or more nonzero entries that are not all equal, and the constant δ. This is a written proof only.
- That R does not change when zeros are added to a vector. This is immediate from the definition, because p vanishes where a vanishes. Lean states Theorem 1 at the vector (1,t,t) with three coordinates and Theorem 2 at the vector (a,b) with two.
- That R is itself a row factor. This is known from the source, and Section 6, Step 4 repeats the argument.
- That the supremum in the definition of R is attained.
- The case of equal entries, which is known from the source.
- The paragraph after Step 5 in Section 4: the route through MacMahon's Master Theorem, the smaller value and the range t ≤ 1/9.
- The expansions for small t (end of Section 4), the lower bound from the 3 × 3 matrix, and the decimal numbers in Section 3. The program `tests/check.py` computes such numbers.
- That the formal definitions match the wording of the source. An AI system compared them by reading both.
- Novelty, credit and the text itself.
