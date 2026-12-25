# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The average M(x, y) over a full turn (Section 1) | [OAMD.CircularL1.circ](lean/Main.lean#L555) (line 555) |
| The set of quotients Q(x, y) (Section 1) | [OAMD.CircularL1.quot](lean/Main.lean#L772) (line 772) |
| The number Vₙ (Section 2) | [OAMD.CircularL1.V](lean/Main.lean#L559) (line 559) |
| Step 1, the squared size of one coordinate | [OAMD.CircularL1.coord](lean/Main.lean#L476) (line 476) |
| Step 1, the weights rⱼ and 1 − rⱼ | [OAMD.CircularL1.split_weight](lean/Main.lean#L497) (line 497) |
| Step 1, one coordinate lies above a mixture of two waves with the same mixture of squares | [OAMD.CircularL1.Pure](lean/Main.lean#L400) (line 400), [OAMD.CircularL1.Mixed](lean/Main.lean#L403) (line 403), [OAMD.CircularL1.coord_mixed](lean/Main.lean#L513) (line 513) |
| Step 1, replacing the coordinates one after the other | [OAMD.CircularL1.mix_low](lean/Main.lean#L414) (line 414) |
| Step 1, the triangle inequality for the plane vectors | [OAMD.CircularL1.plane](lean/Main.lean#L541) (line 541) |
| Step 2, numbering the angles | [OAMD.CircularL1.nodes](lean/Main.lean#L231) (line 231) |
| Step 2, the two integrals over an arc and the bound with F | [OAMD.CircularL1.F](lean/Main.lean#L39) (line 39), [OAMD.CircularL1.arc_int](lean/Main.lean#L160) (line 160), [OAMD.CircularL1.arc_int_sq](lean/Main.lean#L168) (line 168), [OAMD.CircularL1.arc_bound](lean/Main.lean#L182) (line 182) |
| Step 3, the integral of H | [OAMD.CircularL1.H](lean/Main.lean#L301) (line 301), [OAMD.CircularL1.H_int](lean/Main.lean#L305) (line 305) |
| Step 3, the formula for F′ and the concavity of F | [OAMD.CircularL1.F_deriv](lean/Main.lean#L94) (line 94), [OAMD.CircularL1.F_concave](lean/Main.lean#L128) (line 128) |
| Step 3, Jensen's inequality for F | [OAMD.CircularL1.F_sum](lean/Main.lean#L147) (line 147) |
| Step 3, the bound for the integral of H² | [OAMD.CircularL1.H_low0](lean/Main.lean#L312) (line 312), [OAMD.CircularL1.H_low](lean/Main.lean#L371) (line 371) |
| Step 4, Vₙ in terms of F | [OAMD.CircularL1.F_ang](lean/Main.lean#L576) (line 576), [OAMD.CircularL1.V_eq](lean/Main.lean#L583) (line 583) |
| Step 4, M(x, y) ≥ Vₙ(‖x‖² + ‖y‖²) | [OAMD.CircularL1.circ_low](lean/Main.lean#L618) (line 618) |
| Step 5, the sum E, its period, its form on one arc and its integral | [OAMD.CircularL1.E](lean/Main.lean#L668) (line 668), [OAMD.CircularL1.E_periodic](lean/Main.lean#L673) (line 673), [OAMD.CircularL1.E_arc](lean/Main.lean#L687) (line 687), [OAMD.CircularL1.E_int](lean/Main.lean#L711) (line 711) |
| Step 5, the pair (1, …, 1), (1, w, …, wⁿ⁻¹) has quotient Vₙ | [OAMD.CircularL1.ones](lean/Main.lean#L648) (line 648), [OAMD.CircularL1.roots](lean/Main.lean#L645) (line 645), [OAMD.CircularL1.circ_fourier](lean/Main.lean#L734) (line 734) |
| **Part (a) of the theorem**: Vₙ is the smallest quotient; L(ℓ₁ⁿ) = Vₙ | [OAMD.CircularL1.lower_l1](lean/Main.lean#L782) (line 782), [OAMD.CircularL1.lower_l1_eq](lean/Main.lean#L796) (line 796) |
| V₂ = 1/2 + 1/π | [OAMD.CircularL1.V_two](lean/Main.lean#L800) (line 800) |
| V₃ < 1/2 + 1/π | [OAMD.CircularL1.V_three_lt](lean/Main.lean#L810) (line 810) |
| From part (c): Vₙ₊₁ ≤ Vₙ | [OAMD.CircularL1.V_succ_le](lean/Main.lean#L823) (line 823) |

## How to read the formal statements

- Complex ℓ₁ⁿ is Mathlib's `PiLp 1 (fun _ : Fin n => ℂ)`. `lean/Audit.lean` confirms that the norm is |x₁| + … + |xₙ|. The hypothesis on n is n ≥ 1.
- The average is an integral over t from 0 to 2π divided by 2π.
- The set of quotients contains only pairs (x, y) ≠ (0, 0), as in the source. The denominator is then positive.
- `IsLeast` says that the number belongs to the set of quotients and that no quotient is smaller. So the infimum is attained, and the default value that Lean gives to
  the infimum of an unbounded set plays no role.
- `lean/Audit.lean` restates part (a), V₃ < 1/2 + 1/π and Vₙ₊₁ ≤ Vₙ without any definition of this study and derives them from the declarations above. Part (a) is there in
  two statements: `audit_lower_l1` says that Vₙ is the smallest quotient, and `audit_pair` says that the pair (1, …, 1), (1, w, …, wⁿ⁻¹) has the quotient Vₙ. The file also prints the
  axioms used.
- In Lean the coordinates and the roots of unity are numbered from 0 to n − 1.

## What Lean does not check

- Part (b), the description of all pairs that attain the value. Its proof in Section 6 is written only.
- From part (c): that the decrease is strict, the limit 8/π² and the expansion for large n.
- Section 4 on polygons.
- The comparison with U(ℓ∞ⁿ), the statement that the lower bound in Corollary 7.5 of the source is never exact, and that the upper bound is not exact for n ≥ 4 as a separate
  statement. The last one follows from V₃ < 1/2 + 1/π and Vₙ₊₁ ≤ Vₙ.
- The worked example and the decimals. The program `tests/check.py` checks them numerically.
- That the formal definitions match those of the source. AI systems compared them. No human has.
- Novelty, credit and the text itself.
