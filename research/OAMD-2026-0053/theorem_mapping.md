# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The sector condition and the set of dominating matrices (Section 1) | [OAMD.SectorialQuadratic.Sectorial](lean/Main.lean#L34) (line 34), [OAMD.SectorialQuadratic.Admissible](lean/Main.lean#L40) (line 40) |
| The least constant μ of the theorem, first as a square root in s = sin α (Section 2) | [OAMD.SectorialQuadratic.coeff](lean/Main.lean#L785) (line 785) |
| The equality of the two formulas for μ | [OAMD.SectorialQuadratic.coeff_closed_form](lean/Main.lean#L1241) (line 1241) |
| The matrices R and J, and S² = R² + J² (Section 4) | [OAMD.SectorialQuadratic.reM](lean/Main.lean#L824) (line 824), [OAMD.SectorialQuadratic.imM](lean/Main.lean#L825) (line 825), [OAMD.SectorialQuadratic.parts_sq](lean/Main.lean#L856) (line 856) |
| S is positive definite when T is sectorial (Section 4) | [OAMD.SectorialQuadratic.modulus_posDef](lean/Main.lean#L871) (line 871) |
| The condition for domination in terms of forms, in both directions (Section 4) | [OAMD.SectorialQuadratic.block_psd](lean/Main.lean#L200) (line 200), [OAMD.SectorialQuadratic.block_form](lean/Main.lean#L210) (line 210) |
| Inequality (1) (Step 1) | [OAMD.SectorialQuadratic.tensor_ineq](lean/Main.lean#L558) (line 558) |
| The case where w is a multiple of x (Step 2) | [OAMD.SectorialQuadratic.diag_bound](lean/Main.lean#L892) (line 892) |
| The passage to a matrix of size two (Step 2) | [OAMD.SectorialQuadratic.compress](lean/Main.lean#L684) (line 684), [OAMD.SectorialQuadratic.plane](lean/Main.lean#L704) (line 704) |
| Inequality (4), in real coordinates and without turning M first (Step 3) | [OAMD.SectorialQuadratic.key_real](lean/Main.lean#L281) (line 281) |
| Step 4, in terms of determinants and with another proof | [OAMD.SectorialQuadratic.sector_real](lean/Main.lean#L317) (line 317) |
| Step 5 | [OAMD.SectorialQuadratic.final_real](lean/Main.lean#L349) (line 349) |
| The bound for all pairs x, w and all sizes | [OAMD.SectorialQuadratic.form_bound](lean/Main.lean#L912) (line 912) |
| Part 1 for every size and every P above the quadratic mean | [OAMD.SectorialQuadratic.upper](lean/Main.lean#L1027) (line 1027) |
| The extremal matrix, its quadratic mean and its sector condition (Section 6) | [OAMD.SectorialQuadratic.T0](lean/Main.lean#L1049) (line 1049), [OAMD.SectorialQuadratic.S0](lean/Main.lean#L1050) (line 1050), [OAMD.SectorialQuadratic.S0_sq](lean/Main.lean#L1065) (line 1065), [OAMD.SectorialQuadratic.T0_sectorial](lean/Main.lean#L1072) (line 1072), [OAMD.SectorialQuadratic.witness](lean/Main.lean#L1134) (line 1134) |
| The bound γ ≥ μ for the extremal matrix (Section 6) | [OAMD.SectorialQuadratic.T0_lower](lean/Main.lean#L1114) (line 1114) |
| Parts 1 and 2 together, for the quadratic mean itself | [OAMD.SectorialQuadratic.sharp_coefficient](lean/Main.lean#L1288) (line 1288) |
| μ is the least coefficient valid for all sizes together (Section 2) | [OAMD.SectorialQuadratic.least_coefficient](lean/Main.lean#L1300) (line 1300) |
| 1 < μ, μ < √(1+sin²α), μ < √2 and μ < 1/cos α, for 0 < α < π/2 (part 3) | [OAMD.SectorialQuadratic.coeff_lt](lean/Main.lean#L1214) (line 1214) |
| μ < d₂(α), for 0 < α < π/2 (part 3) | [OAMD.SectorialQuadratic.below_earlier_value](lean/Main.lean#L1272) (line 1272) |

## How to read the formal statements

- |T|₂ appears as a positive semidefinite matrix S with S·S = ½(Tᴴ·T + T·Tᴴ). The theorems take S as given with these
  properties. The absolute values |T| and |T*| do not appear.
- `coeff α` is the least constant μ for p = 2. It is not the number min(2^(1/p), 1/cos α), which the source calls c_p(α).
- `Sectorial α T` is the condition of Section 1 for all vectors x with x*x = 1: the real part of x*Tx is
  positive, and the modulus of the imaginary part is at most tan α times the real part.
- `Admissible P T` says that P is positive semidefinite and that the block matrix with rows (P, T) and
  (Tᴴ, P) is positive semidefinite.
- `coeff α` is the second formula for μ in the theorem of Section 2. `coeff_closed_form` gives a number g > 1 with
  g + 1/g = 2 + sin²α and coeff α = g/√(2g−1).
- In `sharp_coefficient` the lower bound ranges over all real γ, including negative ones. For those the
  scaled matrix is not positive semidefinite, so the condition fails.
- `lean/Audit.lean` restates part 1, part 2, the version with P, the inequalities of part 3 that contain μ, and the equality
  of the two formulas without the definitions of this study, and derives them from the declarations above.
- The general lemmas on forms, negative eigenvectors and block matrices at the start of `lean/Main.lean` are the same
  as in the verified note OAMD-2026-0042.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- That a positive semidefinite square root exists and is unique, which is standard. The matrix S for the extremal
  matrix is given explicitly.
- That |T|₂ ≤ |T|ₚ for p ≥ 2, which is part of Proposition 2.3 of the source.
- The inequalities √(1+sin²α) < d₂(α) < c₂(α) as separate statements.
- The derivation from Drury's theorem in Section 9 that √(1+sin²α) is a valid coefficient.
- The limit of μ as α tends to 90 degrees, the remarks in Section 2 on fixed sizes n > 2 and on size one, and the remarks on α = 0 in Sections 1, 2 and 7.
- Section 7: the triangle inequality for sums, that the same coefficient is best there, and the remark on the trace norm.
- The numbers in the table and the worked example. The program `tests/check.py` checks them.
- The numerical remarks in Section 10.
- Novelty, credit and the text itself.
