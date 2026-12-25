# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The average of ‖x + eⁱᵗy‖^q over a full turn (Section 1) | [OAMD.CircularMeans.circ](lean/Main.lean#L481) (line 481) |
| The set of quotients V_q(x, y) (Section 1) | [OAMD.CircularMeans.vals](lean/Main.lean#L485) (line 485) |
| The numbers H(p, q) and k(q) (Section 2) | [OAMD.CircularMeans.H](lean/Main.lean#L489) (line 489), [OAMD.CircularMeans.K](lean/Main.lean#L493) (line 493) |
| Concavity (ε = 1) or convexity (ε = −1) of z ↦ z^s | [OAMD.CircularMeans.P](lean/Main.lean#L32) (line 32), [OAMD.CircularMeans.P_one](lean/Main.lean#L51) (line 51), [OAMD.CircularMeans.P_neg](lean/Main.lean#L57) (line 57) |
| Lemma A | [OAMD.CircularMeans.Gu](lean/Main.lean#L94) (line 94), [OAMD.CircularMeans.Gu_mono](lean/Main.lean#L100) (line 100) |
| Lemma B, one exchange | [OAMD.CircularMeans.swap](lean/Main.lean#L70) (line 70) |
| Lemma B, half a turn | [OAMD.CircularMeans.mid](lean/Main.lean#L63) (line 63), [OAMD.CircularMeans.half_turn](lean/Main.lean#L124) (line 124) |
| **Lemma B**, both directions | [OAMD.CircularMeans.W](lean/Main.lean#L116) (line 116), [OAMD.CircularMeans.W_four_aux](lean/Main.lean#L146) (line 146), [OAMD.CircularMeans.W_four](lean/Main.lean#L170) (line 170) |
| Section 5, the substitutions and the average of the four terms | [OAMD.CircularMeans.int_shift](lean/Main.lean#L185) (line 185), [OAMD.CircularMeans.int_refl](lean/Main.lean#L191) (line 191), [OAMD.CircularMeans.W_int](lean/Main.lean#L226) (line 226) |
| Section 5, the squared size of one coordinate | [OAMD.CircularMeans.coord](lean/Main.lean#L412) (line 412), [OAMD.CircularMeans.coord_unit](lean/Main.lean#L433) (line 433) |
| Section 5, formula (1) | [OAMD.CircularMeans.waves](lean/Main.lean#L467) (line 467) |
| Section 5, formula (2): Minkowski’s inequality and its reversed form | [OAMD.CircularMeans.N](lean/Main.lean#L353) (line 353), [OAMD.CircularMeans.N_add_le](lean/Main.lean#L363) (line 363), [OAMD.CircularMeans.N_add_ge](lean/Main.lean#L369) (line 369), [OAMD.CircularMeans.mink_le](lean/Main.lean#L652) (line 652), [OAMD.CircularMeans.mink_ge](lean/Main.lean#L658) (line 658) |
| Section 5, the bounds with H(p, q) | [OAMD.CircularMeans.bound_H](lean/Main.lean#L536) (line 536) |
| Section 5, one coordinate: E(1 + h cos t)^m against k(q) | [OAMD.CircularMeans.wave_int](lean/Main.lean#L276) (line 276) |
| Section 5, the bounds with k(q) | [OAMD.CircularMeans.W_int_k](lean/Main.lean#L302) (line 302), [OAMD.CircularMeans.bound_K](lean/Main.lean#L552) (line 552) |
| Some pair has quotient H(p, q); the proof uses (1, 1), (1, −1) | [OAMD.CircularMeans.mem_H](lean/Main.lean#L580) (line 580) |
| Some pair has quotient k(q); the proof uses (1, 0), (1, 0) | [OAMD.CircularMeans.mem_K](lean/Main.lean#L616) (line 616) |
| **Theorem 1(a)**, q ≤ p: H(p, q) is the largest quotient for 2 ≤ p < ∞ | [OAMD.CircularMeans.max_H](lean/Main.lean#L666) (line 666) |
| **Theorem 1(a)**, q ≥ p: k(q) is the largest quotient for 2 ≤ p < ∞ | [OAMD.CircularMeans.max_K](lean/Main.lean#L677) (line 677) |
| **Theorem 1(b)**, q ≥ p: H(p, q) is the smallest quotient for 1 ≤ p ≤ 2 | [OAMD.CircularMeans.min_H](lean/Main.lean#L689) (line 689) |
| **Theorem 1(b)**, q ≤ p: k(q) is the smallest quotient for 1 ≤ p ≤ 2 | [OAMD.CircularMeans.min_K](lean/Main.lean#L700) (line 700) |

## How to read the formal statements

- Complex ℓₚ² is Mathlib's `PiLp p (fun _ : Fin 2 => ℂ)`. Here `p` is an extended real number, and the hypotheses say 2 ≤ p < ∞ or 1 ≤ p ≤ 2. `lean/Audit.lean` confirms that the norm is
  (|x₁|ᵖ + |x₂|ᵖ)^(1/p). The exponent `q` is a real number with q > 0. In the cases q ≥ p this follows from the hypothesis and is not stated separately.
- The average is an integral over t from 0 to 2π divided by 2π. Its integrand is continuous for q > 0.
- Quotients are taken only over pairs (x, y) ≠ (0, 0). The denominator is then positive.
- `IsGreatest` says that the number is a quotient and that no quotient is larger. `IsLeast` is the same with "smaller".
- A sign ε = 1 or ε = −1 lets one lemma serve both directions. For ε = −1 an inequality ε·a ≤ ε·b means b ≤ a.
- `lean/Audit.lean` restates the four cases of Theorem 1 without any definition of this study and derives them from the declarations above. It also shows that both formulas give 1 for
  p = q = 2, and prints the axioms used.

## What Lean does not check

- Section 2: that H(p, q) > k(q) for q < p and H(p, q) < k(q) for q > p, and the table.
- The worked example and all decimals. The program `tests/check.py` checks them numerically.
- The remarks at the end of Section 5, in particular the range 0 < p < 1.
- All of Section 6: Proposition 2 and Corollaries 3 and 4 have written proofs only.
- That the formal definitions match those of the source. An AI system compared them. No human has.
- The mathematical remarks in Sections 8 and 9: the case of one coordinate as stated there, the argument with two applications of Minkowski's inequality, the remark on p = 2, how the classical theorem on rearrangements gives the cases with H(p, q), the values at the pair (1,0), (0,1), and the remarks on more coordinates (the largest value for even p = 2d, q ≤ p and at least d + 1 coordinates, and the smallest value for p = 2 and q ≥ 2).
- Every statement about the work of others, novelty, credit and the text itself.
