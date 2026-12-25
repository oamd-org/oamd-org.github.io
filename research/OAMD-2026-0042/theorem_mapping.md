# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The absolute value, described as a positive semidefinite square root; the sector condition; the set of dominating matrices (Section 1) | [OAMD.SectorialModulus.IsModulus](lean/Main.lean#L26) (line 26), [OAMD.SectorialModulus.Sectorial](lean/Main.lean#L29) (line 29), [OAMD.SectorialModulus.Admissible](lean/Main.lean#L35) (line 35) |
| The coefficient √(1+sin²α) | [OAMD.SectorialModulus.coeff](lean/Main.lean#L350) (line 350) |
| X² ≤ Y² implies X ≤ Y for positive semidefinite X, Y (used for p = 2) | [OAMD.SectorialModulus.sub_psd_of_sq](lean/Main.lean#L207) (line 207) |
| (F1), in both directions | [OAMD.SectorialModulus.block_psd](lean/Main.lean#L252) (line 252), [OAMD.SectorialModulus.block_form](lean/Main.lean#L262) (line 262) |
| (F2) | [OAMD.SectorialModulus.modulus_block](lean/Main.lean#L270) (line 270) |
| The sector condition with a cross term (Step 3) | [OAMD.SectorialModulus.sector_cross](lean/Main.lean#L316) (line 316) |
| Inequality (1) (Steps 1 to 3) | [OAMD.SectorialModulus.core](lean/Main.lean#L356) (line 356) |
| Part 1 for every size and every P above the average modulus (Theorem, Step 4) | [OAMD.SectorialModulus.upper](lean/Main.lean#L407) (line 407) |
| Part 1 for p = 2 | [OAMD.SectorialModulus.quadratic_modulus](lean/Main.lean#L619) (line 619) |
| The extremal matrix, its two absolute values and its sector condition (Step 5) | [OAMD.SectorialModulus.T0](lean/Main.lean#L438) (line 438), [OAMD.SectorialModulus.H0](lean/Main.lean#L439) (line 439), [OAMD.SectorialModulus.H0_modulus](lean/Main.lean#L454) (line 454), [OAMD.SectorialModulus.K0_modulus](lean/Main.lean#L467) (line 467), [OAMD.SectorialModulus.T0_sectorial](lean/Main.lean#L473) (line 473) |
| The bound γ ≥ c for the extremal matrix (Step 5) | [OAMD.SectorialModulus.T0_lower](lean/Main.lean#L528) (line 528) |
| Parts 1, 2 and 3 of the Theorem together, for the average modulus | [OAMD.SectorialModulus.sharp_coefficient](lean/Main.lean#L542) (line 542) |
| √(1+sin²α) is the least coefficient valid for all sizes together (Section 2) | [OAMD.SectorialModulus.least_coefficient](lean/Main.lean#L610) (line 610) |
| The coefficient is below d₁(α) and d₂(α) (Section 7) | [OAMD.SectorialModulus.below_earlier_value](lean/Main.lean#L592) (line 592) |

## How to read the formal statements

- `IsModulus H T` says that H is positive semidefinite and H·H = Tᴴ·T, so H is |T|. `IsModulus K Tᴴ`
  says the same for |T*|. The theorems take H and K as given with these properties.
- `Sectorial α T` is the condition of Section 1 for all vectors x with x*x = 1: the real part of x*Tx is
  positive, and the modulus of the imaginary part is at most tan α times the real part.
- `Admissible P T` says that P is positive semidefinite and that the block matrix with rows (P, T) and
  (Tᴴ, P) is positive semidefinite.
- In the extremal matrix `T0 c Y W` the letters stand for Y = y/c and W = s²/c, so Y² + W² = 1.
- In `sharp_coefficient` the lower bound ranges over all real γ, including negative ones. For those the
  scaled average is not positive semidefinite, so the condition fails.
- `lean/Audit.lean` restates part 1, part 2, part 3, the case p = 2 and the comparison with d₁ and d₂
  without the definitions of this study, and derives them from the declarations above.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- That a positive semidefinite square root exists and is unique, which is standard. The matrices H and K
  for the extremal matrix are given explicitly.
- That |T|₁ ≤ |T|ₚ for p ≥ 1, which is Proposition 2.3 of the source. Part 1 for p = 2 does not need it.
- The remarks in Section 2 on fixed sizes n > 2, on size one and on α = 0.
- Step 7: that the same coefficient is best if it has to serve all finite sums of sectorial matrices, in inequality (3) of
  the source and in the operator norm.
- The numbers in the table and the worked example. The program `tests/check.py` checks them.
- Section 7: that the earlier coefficient dₚ(α) is valid, that it is below cₚ(α), the comparison for orders
  between 1 and 2 other than 1 and 2 themselves, and the consequence for sums.
- Section 9: that part 1 follows from Drury's theorem.
- The numerical remarks in Section 10.
- Novelty, credit and the text itself.
