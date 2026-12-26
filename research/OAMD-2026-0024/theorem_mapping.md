# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Black vertices, zero forcing sets, the number Z (Section 1) | [OAMD.GridPowers.Black](lean/Main.lean#L16) (line 16), [OAMD.GridPowers.IsZF](lean/Main.lean#L21) (line 21), [OAMD.GridPowers.zeroForcingNumber](lean/Main.lean#L23) (line 23) |
| The k-th power, defined through walks of length at most k (Section 1) | [OAMD.GridPowers.power](lean/Main.lean#L27) (line 27) |
| The k-th power of the b by ℓ grid | [OAMD.GridPowers.gridPower](lean/Main.lean#L946) (line 946) |
| Neighbours in the power are different vertices at distance at most k, with the distance formula of Section 1 | [OAMD.GridPowers.gridPower_adj](lean/Main.lean#L949) (line 949) |
| Lemma 1, for a matrix given as a product through a space of dimension R | [OAMD.GridPowers.rank_bound](lean/Main.lean#L33) (line 33) |
| The maps L_n and the polynomials q_t (Section 5) | [OAMD.GridPowers.Lin](lean/Main.lean#L81) (line 81), [OAMD.GridPowers.gs](lean/Main.lean#L94) (line 94) |
| q_t is monic of degree t and orthogonal to lower degrees (Section 5) | [OAMD.GridPowers.gs_monic](lean/Main.lean#L118) (line 118), [OAMD.GridPowers.gs_natDegree](lean/Main.lean#L122) (line 122), [OAMD.GridPowers.gs_orth_low](lean/Main.lean#L146) (line 146) |
| Conditions (a) and (b) | [OAMD.GridPowers.Good](lean/Main.lean#L178) (line 178) |
| Condition (c) | [OAMD.GridPowers.Good.zero'](lean/Main.lean#L712) (line 712) |
| The recursion for the coefficients of q_N (proof of Lemma 2) | [OAMD.GridPowers.top_rel](lean/Main.lean#L248) (line 248), [OAMD.GridPowers.top_coeff](lean/Main.lean#L281) (line 281) |
| Induction step of Lemma 2, and Lemma 2 | [OAMD.GridPowers.good_step](lean/Main.lean#L335) (line 335), [OAMD.GridPowers.exists_good](lean/Main.lean#L469) (line 469) |
| The map T on polynomials in x and y (Section 5) | [OAMD.GridPowers.T](lean/Main.lean#L586) (line 586) |
| Lemma 3, as existence of a suitable c | [OAMD.GridPowers.pattern](lean/Main.lean#L721) (line 721) |
| The product Φ, its expansion, and the formula for its coefficients (Section 6) | [OAMD.GridPowers.Phi](lean/Main.lean#L490) (line 490), [OAMD.GridPowers.Phi_eq](lean/Main.lean#L536) (line 536), [OAMD.GridPowers.qb_closed](lean/Main.lean#L512) (line 512) |
| The coefficients of Φ are nonzero (Section 6) | [OAMD.GridPowers.qb_ne_zero](lean/Main.lean#L564) (line 564) |
| T gives zero on all multiples of ΦΦ' (Section 6) | [OAMD.GridPowers.T_Phi_full](lean/Main.lean#L685) (line 685) |
| Matrix with the right pattern that factors through dimension b(ℓ−k) (Section 6) | [OAMD.GridPowers.core](lean/Main.lean#L806) (line 806) |
| Matrix with the right pattern that factors through dimension b+ℓ−1−k (Section 7) | [OAMD.GridPowers.core2](lean/Main.lean#L838) (line 838) |
| Upper bound of Theorem 1 (Section 6) | [OAMD.GridPowers.upper](lean/Main.lean#L969) (line 969) |
| Upper bound of Theorem 2 (Section 7) | [OAMD.GridPowers.upper2](lean/Main.lean#L1022) (line 1022) |
| Exchanging b and ℓ does not change Z | [OAMD.GridPowers.zf_swap](lean/Main.lean#L1126) (line 1126) |
| **Theorem 1** | [OAMD.GridPowers.zeroForcingNumber_gridPower](lean/Main.lean#L1133) (line 1133) |
| **Theorem 2** | [OAMD.GridPowers.zeroForcingNumber_gridPower_large](lean/Main.lean#L1140) (line 1140) |
| **Corollary** | [OAMD.GridPowers.printed_iff](lean/Main.lean#L1148) (line 1148) |
| Z = 2 for (b, ℓ, k) = (3, 2, 1) (Section 1) | [OAMD.GridPowers.printed_example](lean/Main.lean#L1158) (line 1158) |

## How to read the formal statements

- The vertices are pairs (r, t) with r < b and t < l, both counted from 0. The letter l in Lean is ℓ in the text.
- `Black` is the smallest set of vertices that contains the starting set and is closed under the move. The text describes the
  game move by move. For a finite graph the two descriptions agree.
- Lean divides by zero without complaint, giving zero. So `gs` is defined for every degree t, while the text stops when a denominator
  is zero. `Good` still means the same as in the text: the first zero denominator L_n(q_s²) with s < n violates condition (b) with j = 0
  and both indices equal to s.
- `zeroForcingNumber` is the smallest size of a finite starting set that turns everything black.
- Theorem 2 is stated with subtraction of natural numbers. Under its hypotheses no subtraction is cut off at zero: k ≤ b+l−2 and
  b+l−1−k ≤ min(b, l) ≤ b·l.
- `lean/Audit.lean` states Theorems 1 and 2 and the Corollary with Mathlib notions only. It uses the graph distance and describes zero forcing sets
  through vertex sets that are closed under the move. It then derives the statements from the declarations above.

## What Lean does not check

- Theorem 3 on real symmetric matrices. It is a written proof.
- The examples and the matrix with four rows in Sections 3 and 4.
- The remarks after Theorem 2: that the power is complete from k = b+ℓ−2 on, and that the condition in Theorem 1 cannot be relaxed.
- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- The search over small grids. The program `tests/check.py` does it.
- Novelty, credit and the text itself.
