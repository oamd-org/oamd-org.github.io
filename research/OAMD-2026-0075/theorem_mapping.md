# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The farthest distance M(ρ), the set of quotients M(t)/M(r), the set of quotients in the constant, and the constant (Section 1) | [OAMD.TwoRadii.circMax](lean/Main.lean#L567) (line 567), [OAMD.TwoRadii.radiiQuotients](lean/Main.lean#L572) (line 572), [OAMD.TwoRadii.quotients](lean/Main.lean#L576) (line 576), [OAMD.TwoRadii.DWC](lean/Main.lean#L581) (line 581) |
| The norm of H₁ ⊕₁ H₂ is ‖x₁‖ + ‖x₂‖ | [OAMD.TwoRadii.norm_sum](lean/Main.lean#L623) (line 623) |
| The supremum over rotations is a maximum, in every complex normed space | [OAMD.TwoRadii.circMax_attained](lean/Main.lean#L613) (line 613) |
| Step 1, pairing | [OAMD.TwoRadii.align](lean/Main.lean#L285) (line 285), [OAMD.TwoRadii.pairing](lean/Main.lean#L459) (line 459) |
| Step 2, the numbers P and R; Step 4, the second bound | [OAMD.TwoRadii.two_numbers](lean/Main.lean#L476) (line 476) |
| Step 3, the common phase | [OAMD.TwoRadii.common_phase](lean/Main.lean#L308) (line 308) |
| Step 3, interpolation (with ≥ in place of the first equality) | [OAMD.TwoRadii.scalar_interp](lean/Main.lean#L324) (line 324), [OAMD.TwoRadii.norm_comb](lean/Main.lean#L391) (line 391), [OAMD.TwoRadii.interp](lean/Main.lean#L403) (line 403) |
| Step 5, exactly one p in (0,1) | [OAMD.TwoRadii.exists_unique_p](lean/Main.lean#L134) (line 134) |
| Step 6, one inequality, and equality for P = p | [OAMD.TwoRadii.phi_sq](lean/Main.lean#L173) (line 173), [OAMD.TwoRadii.one_ineq](lean/Main.lean#L180) (line 180), [OAMD.TwoRadii.one_eq](lean/Main.lean#L196) (line 196) |
| Step 7, upper bound P + tR ≤ Φ(r,t)·M(r) | [OAMD.TwoRadii.two_radii_core](lean/Main.lean#L209) (line 209) |
| Step 8, the pair of vectors and its two estimates | [OAMD.TwoRadii.extremal_pair](lean/Main.lean#L635) (line 635) |
| **Theorem 1**: Φ(r,t) is attained and is the largest quotient | [OAMD.TwoRadii.two_radii](lean/Main.lean#L689) (line 689) |
| **Corollary 3**: the case t = 1 | [OAMD.TwoRadii.one_and_r](lean/Main.lean#L726) (line 726) |
| Theorem 2, upper bound (by a route that does not use Theorem 1, as in the companion study OAMD-2026-0017) | [OAMD.TwoRadii.real_core](lean/Main.lean#L29) (line 29), [OAMD.TwoRadii.one_var](lean/Main.lean#L122) (line 122), [OAMD.TwoRadii.quotient_le](lean/Main.lean#L747) (line 747) |
| The number d and the equation 2d² + d − 2 = 0 | [OAMD.TwoRadii.d](lean/Main.lean#L98) (line 98), [OAMD.TwoRadii.d_eq](lean/Main.lean#L100) (line 100) |
| **Theorem 2**: the value is attained and is the largest quotient; the constant equals it | [OAMD.TwoRadii.dwc_sum](lean/Main.lean#L771) (line 771), [OAMD.TwoRadii.dwc_sum_eq](lean/Main.lean#L798) (line 798) |

## How to read the formal statements

- `E` and `F` are any nonzero complex inner product spaces. Completeness is not assumed. `WithLp 1 (E × F)` is Mathlib's space of pairs with the norm ‖x‖ + ‖y‖.
- The maximum over rotations is written as a supremum over the complex numbers of modulus one. The third row shows that it is attained.
- Lean divides by zero without complaint, giving zero. This does not matter here, because M(r) is at least 1 for unit vectors (`one_le_circ`), and r and p are positive in Theorem 1 and Corollary 3, the only theorems that divide by them. Theorem 2 also allows r = 0.
- Theorem 1 is split in two. `exists_unique_p` gives the number p. `two_radii` holds for every p in (0,1) that satisfies the equation. `lean/Audit.lean` puts the two together. `IsGreatest` says that the number belongs to the set of quotients and that no quotient is larger.
- Mathlib's inner product is linear in the second argument, the one in the paper in the first. This only exchanges the two places.
- `lean/Audit.lean` restates the theorems without any definition of this study and derives them from the declarations above. It also prints the axioms used, and it contains the case H₁ = H₂ = ℂ of Theorem 2.

## What Lean does not check

- That the formal definition of the constant matches formula (1) of arXiv:2612.38658v1. AI systems compared them by reading both. No human has. The source defines the constant for Banach spaces.
- The closed form √((71+17√17)/32) and all decimals. The program `tests/check.py` compares the closed form with the formula numerically.
- The worked example. The program tests its numbers, except the values 14/11 and 10/7 for a Hilbert space and for the maximum norm, which it only prints.
- The remark on three summands, the remark on the Grothendieck constant in Section 7, and the statements in Section 8.
- The bound 1 + t − r for every space, and the statements about Hilbert spaces and about the maximum norm in Section 1.
- The results of arXiv:2612.38658v1 and arXiv:2612.28383v1 in the generality stated there: the range of the constant, the case of Hilbert spaces, formula (2) for all Banach spaces, the value 2 − r for the maximum norm, and the result on Jarosz constants. Lean proves again their special cases used here (Step 1, and the pair of Step 8 with the lower bound in Theorem 2), and also the case H₁ = H₂ = ℂ of Theorem 2, which is due to the companion study OAMD-2026-0017.
- Novelty, credit and the text itself.
