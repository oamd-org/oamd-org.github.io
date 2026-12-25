# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The average M(x, y) over a full turn (Section 1) | [OAMD.CircularNJ.circ](lean/Main.lean#L380) (line 380) |
| The set of quotients Q(x, y) and the constants U(X) and L(X) (Section 1) | [OAMD.CircularNJ.quot](lean/Main.lean#L503) (line 503), [OAMD.CircularNJ.upperConst](lean/Main.lean#L854) (line 854), [OAMD.CircularNJ.lowerConst](lean/Main.lean#L857) (line 857) |
| The number Bₚ (Section 1) | [OAMD.CircularNJ.B](lean/Main.lean#L384) (line 384) |
| ‖x‖² as N(‖x₁‖², ‖x₂‖²) in complex ℓₚ² (Section 4) | [OAMD.CircularNJ.N](lean/Main.lean#L221) (line 221), [OAMD.CircularNJ.nsq](lean/Main.lean#L369) (line 369) |
| Step 1, the squared size of one coordinate | [OAMD.CircularNJ.coord](lean/Main.lean#L346) (line 346) |
| Step 1, the weights ρ that do not depend on t | [OAMD.CircularNJ.split_weight](lean/Main.lean#L242) (line 242) |
| Step 1, Minkowski's inequality and its reversed form | [OAMD.CircularNJ.N_add_le](lean/Main.lean#L231) (line 231), [OAMD.CircularNJ.N_add_ge](lean/Main.lean#L678) (line 678) |
| Step 1, the average of four integrals | [OAMD.CircularNJ.N_split](lean/Main.lean#L253) (line 253), [OAMD.CircularNJ.mix_le](lean/Main.lean#L273) (line 273), [OAMD.CircularNJ.N_int](lean/Main.lean#L295) (line 295) |
| Step 2, concavity of t ↦ t^(1/r) in the form used | [OAMD.CircularNJ.conc_rpow](lean/Main.lean#L45) (line 45), [OAMD.CircularNJ.mid_concave](lean/Main.lean#L60) (line 60) |
| Step 2, the four substitutions and the four-point inequality | [OAMD.CircularNJ.int_shift](lean/Main.lean#L32) (line 32), [OAMD.CircularNJ.int_refl](lean/Main.lean#L38) (line 38), [OAMD.CircularNJ.W_four](lean/Main.lean#L137) (line 137), [OAMD.CircularNJ.W_int](lean/Main.lean#L170) (line 170) |
| Step 3, one exchange | [OAMD.CircularNJ.swap_concave](lean/Main.lean#L69) (line 69), [OAMD.CircularNJ.G_swap](lean/Main.lean#L116) (line 116) |
| Step 4, the integral I and its value | [OAMD.CircularNJ.I0](lean/Main.lean#L270) (line 270), [OAMD.CircularNJ.I0_eq](lean/Main.lean#L387) (line 387), [OAMD.CircularNJ.const_eq](lean/Main.lean#L428) (line 428) |
| Upper bound: M(x, y) ≤ Bₚ(‖x‖² + ‖y‖²) for 2 ≤ p < ∞ | [OAMD.CircularNJ.circ_le](lean/Main.lean#L434) (line 434) |
| The pair (1, 1), (1, −1) has quotient Bₚ | [OAMD.CircularNJ.circ_hadamard](lean/Main.lean#L461) (line 461), [OAMD.CircularNJ.hadamard_mem](lean/Main.lean#L512) (line 512) |
| The case 1 ≤ p ≤ 2, with every inequality reversed | [OAMD.CircularNJ.mid_convex](lean/Main.lean#L532) (line 532), [OAMD.CircularNJ.swap_convex](lean/Main.lean#L540) (line 540), [OAMD.CircularNJ.G_swap'](lean/Main.lean#L579) (line 579), [OAMD.CircularNJ.W_four'](lean/Main.lean#L597) (line 597), [OAMD.CircularNJ.W_int'](lean/Main.lean#L628) (line 628), [OAMD.CircularNJ.N_split'](lean/Main.lean#L720) (line 720), [OAMD.CircularNJ.le_mix](lean/Main.lean#L737) (line 737), [OAMD.CircularNJ.N_int'](lean/Main.lean#L759) (line 759), [OAMD.CircularNJ.circ_ge](lean/Main.lean#L820) (line 820) |
| **Theorem 1**, 2 ≤ p < ∞: Bₚ is the largest quotient; U(ℓₚ²) = Bₚ | [OAMD.CircularNJ.upper](lean/Main.lean#L522) (line 522), [OAMD.CircularNJ.upper_eq](lean/Main.lean#L859) (line 859) |
| **Theorem 1**, 1 ≤ p ≤ 2: Bₚ is the smallest quotient; L(ℓₚ²) = Bₚ | [OAMD.CircularNJ.lower](lean/Main.lean#L841) (line 841), [OAMD.CircularNJ.lower_eq](lean/Main.lean#L862) (line 862) |

## How to read the formal statements

- Complex ℓₚ² is Mathlib's `PiLp p (fun _ : Fin 2 => ℂ)`. Here `p` is an extended real number, and the hypotheses say 2 ≤ p < ∞ or 1 ≤ p ≤ 2.
  `lean/Audit.lean` confirms that the norm is (|x₁|ᵖ + |x₂|ᵖ)^(1/p).
- The average is an integral over t from 0 to 2π divided by 2π. The definitions make sense for every complex normed space. For the zero space the set of quotients is empty and Lean gives both constants the value 0.
- The set of quotients contains only pairs (x, y) ≠ (0, 0), as in the source. The denominator is then positive.
- `IsGreatest` says that the number belongs to the set of quotients and that no quotient is larger. `IsLeast` is the same with "smaller". So the
  supremum and infimum are attained, and the default value that Lean gives to the supremum of an unbounded set plays no role.
- `lean/Audit.lean` restates both halves of Theorem 1 without any definition of this study and derives them from the declarations above. It
  also prints the axioms used.

## What Lean does not check

- That the formal definitions match formulas (2.1) to (2.3) and (7.10) of the source. AI systems compared them with the source. No human has.
- Section 5: the reading of the remark by Pavlović and the calculation for p = 1. Lean does prove that B₁, given by the integral, is the smallest quotient
  in complex ℓ₁². It does not evaluate the integral as 1/2 + 1/π.
- Section 6: the number Kₚ, Proposition 2 and the comparison with Bₚ.
- The worked example and all decimals. The program `tests/check.py` checks them numerically.
- The results credited to others, except that the quotient of the pair (1, 1), (1, −1) is Bₚ, which is proved again.
- Novelty, credit and the text itself.
