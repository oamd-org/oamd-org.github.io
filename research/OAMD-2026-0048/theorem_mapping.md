# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The sums K(u) and S(u) (Section 1) | [OAMD.FaceMaclaurin.cliqueSum](lean/Main.lean#L540) (line 540), [OAMD.FaceMaclaurin.powerSum](lean/Main.lean#L544) (line 544) |
| The numbers d_i (Theorem A′) | [OAMD.FaceMaclaurin.vertexPart](lean/Main.lean#L657) (line 657) |
| Inequality (1), Snellman's Theorem 1 | [OAMD.FaceMaclaurin.maclaurin_le](lean/Main.lean#L599) (line 599) |
| **Theorem A**, equality exactly for constant weights | [OAMD.FaceMaclaurin.equality_iff](lean/Main.lean#L615) (line 615) |
| **Theorem A′**, inequality (2) with the loss term | [OAMD.FaceMaclaurin.maclaurin_with_loss](lean/Main.lean#L662) (line 662) |
| Theorem A restated without the definitions of this study | [audit_equality](lean/Audit.lean#L9) (line 9) |
| Strict inequality on [r] for a weight with two different values | [audit_strict](lean/Audit.lean#L27) (line 27) |
| Theorem A′ restated without the definitions of this study | [audit_loss](lean/Audit.lean#L44) (line 44) |
| K and S in terms of v = u^(k−1) (Section 4, Notation) | [OAMD.FaceMaclaurin.KK](lean/Main.lean#L145) (line 145), [OAMD.FaceMaclaurin.SS](lean/Main.lean#L148) (line 148), [OAMD.FaceMaclaurin.translate](lean/Main.lean#L549) (line 549) |
| The case S = 0 | [OAMD.FaceMaclaurin.zero_case](lean/Main.lean#L403) (line 403) |
| Step 1, counting at a vertex | [OAMD.FaceMaclaurin.sum_insert_count](lean/Main.lean#L32) (line 32), [OAMD.FaceMaclaurin.sum_dg](lean/Main.lean#L181) (line 181), [OAMD.FaceMaclaurin.sum_tt](lean/Main.lean#L169) (line 169), [OAMD.FaceMaclaurin.sum_avoid](lean/Main.lean#L185) (line 185) |
| Step 2, estimate (4) for k = 2 | [OAMD.FaceMaclaurin.tt_zero](lean/Main.lean#L414) (line 414) |
| Step 2, Hölder's inequality (5) | [OAMD.FaceMaclaurin.tt_holder](lean/Main.lean#L308) (line 308) |
| Step 2, estimate (4) from the induction hypothesis, with its equality case | [OAMD.FaceMaclaurin.step_bound](lean/Main.lean#L342) (line 342) |
| Step 2, estimate (4) for all k | [OAMD.FaceMaclaurin.vertex_bounds](lean/Main.lean#L524) (line 524) |
| Step 3, Bernoulli's inequality and the sum | [OAMD.FaceMaclaurin.vertex_estimate](lean/Main.lean#L101) (line 101) |
| Steps 3 and 4, inequality (7) and what equality forces | [OAMD.FaceMaclaurin.sum_bounds](lean/Main.lean#L190) (line 190) |
| The induction, with Step 4 | [OAMD.FaceMaclaurin.core](lean/Main.lean#L428) (line 428) |

## How to read the formal statements

- A weight is a real function `u` on finite subsets of a type. Only its values on the subsets of `V` with `k - 1` elements matter, and only these are assumed to be
  nonnegative (in `audit_strict` all values are, for simplicity). The number `r` is the number of elements of `V`.
- The hypotheses are `2 ≤ k` and `k ≤ r`, as in the source. The powers `1/k`, `1/(k-1)` and `k/(k-1)` are powers with real exponents.
- "Constant" means in `equality_iff` that any two faces have the same value, and in `audit_equality` that there is a number `c` with `u B = c` for all faces `B`. There is always a
  face, because `k - 1 ≤ r`.
- The weight zero is allowed in Theorem A. Theorem A′ assumes `S > 0`.
- Inside the proof `k = n + 2`, and the weight `v = u ^ (n + 1)` replaces `u`.

## What Lean does not check

- **Theorem B** (extremal weights of Sós and Straus) and **Theorem C** (extremal coloured families). They have written proofs only.
- The table in Section 3 and the example in Section 5. The program `tests/check.py` recomputes them.
- That (2) is an equality for k = 2, the remark on a shorter route in Section 4, and the stronger loss term in Section 10.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
