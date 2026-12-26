# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The farthest distance M(r), the set of quotients and the constant (Section 1) | [OAMD.CircularDW.circMax](lean/Main.lean#L22) (line 22), [OAMD.CircularDW.quotients](lean/Main.lean#L27) (line 27), [OAMD.CircularDW.DWC](lean/Main.lean#L33) (line 33) |
| The supremum over rotations is a maximum | [OAMD.CircularDW.circMax_attained](lean/Main.lean#L432) (line 432) |
| In every complex normed space the quotients are bounded above (the proof uses the bound 4) | [OAMD.CircularDW.quotients_bdd](lean/Main.lean#L648) (line 648) |
| Complex ℓ₁ⁿ and its norm | [OAMD.CircularDW.L1](lean/Main.lean#L37) (line 37), [OAMD.CircularDW.norm_L1_two](lean/Main.lean#L400) (line 400), [OAMD.CircularDW.norm_L1_three](lean/Main.lean#L537) (line 537) |
| The number d and the equation 2d² + d − 2 = 0 | [OAMD.CircularDW.d](lean/Main.lean#L111) (line 111), [OAMD.CircularDW.d_eq](lean/Main.lean#L113) (line 113) |
| Lower bound, with the pair that attains it (Section 4) | [OAMD.CircularDW.val_mem](lean/Main.lean#L457) (line 457) |
| Step 1, turning the maximum around | [OAMD.CircularDW.align](lean/Main.lean#L148) (line 148), [OAMD.CircularDW.dual_le](lean/Main.lean#L278) (line 278) |
| Step 2 and the assembly of the upper bound for u = (a, b) with a, b ≥ 0 | [OAMD.CircularDW.upper_real](lean/Main.lean#L292) (line 292) |
| Step 1, reduction to nonnegative coordinates | [OAMD.CircularDW.unphase](lean/Main.lean#L161) (line 161), [OAMD.CircularDW.upper_pair](lean/Main.lean#L382) (line 382) |
| Step 3, interpolation | [OAMD.CircularDW.half_angle](lean/Main.lean#L168) (line 168), [OAMD.CircularDW.interp](lean/Main.lean#L187) (line 187) |
| Step 4, one inequality | [OAMD.CircularDW.real_core](lean/Main.lean#L42) (line 42) |
| Step 5, one variable | [OAMD.CircularDW.one_var](lean/Main.lean#L135) (line 135) |
| Every quotient on ℓ₁² is at most the value (Section 5) | [OAMD.CircularDW.quotient_le](lean/Main.lean#L442) (line 442) |
| **Theorem 1**: the value is attained and is the largest quotient; the constant equals it | [OAMD.CircularDW.dwc_l1_two](lean/Main.lean#L523) (line 523), [OAMD.CircularDW.dwc_l1_two_eq](lean/Main.lean#L530) (line 530) |
| The value on ℓ₁² is below 21/10 (Section 6) | [OAMD.CircularDW.val_lt](lean/Main.lean#L580) (line 580) |
| The bound M(r) ≤ 1.157 by three chords (Section 6) | [OAMD.CircularDW.tangent_bound](lean/Main.lean#L540) (line 540), [OAMD.CircularDW.three_arcs](lean/Main.lean#L546) (line 546) |
| A quotient above 21/10 on ℓ₁³ (Section 6) | [OAMD.CircularDW.exists_three](lean/Main.lean#L588) (line 588) |
| **Theorem 2** | [OAMD.CircularDW.dwc_l1_two_lt_three](lean/Main.lean#L664) (line 664) |

## How to read the formal statements

- The definition is stated for every complex normed space. The maximum over rotations is written as
  a supremum over the complex numbers of modulus one. The second row shows that it is attained.
- The comment above `quotients_bdd` says that the supremum is a real supremum because all quotients are at most four. This holds
  only for nonzero spaces. There a unit vector u gives the quotient 2 (take v = u and r = 1), so the set of quotients is not empty.
  In the space that contains only zero the set is empty, and Lean gives the constant the value 0. The text does not use that value.
- Lean divides by zero without complaint, giving zero. This does not matter here, because M(r) is at
  least 1 for unit vectors (`one_le_circ`).
- Theorem 1 is stated with d written out as (√17 − 1)/4. `IsGreatest` says that the number belongs to
  the set of quotients and that no quotient is larger.
- `lean/Audit.lean` restates the two theorems without any definition of this study and derives them
  from the declarations above. It also prints the axioms used.

## What Lean does not check

- That the formal definition matches formula (1) of the source. AI systems compared them by reading both. No human has.
- The closed form √((71+17√17)/32) and all decimals. The program `tests/check.py` checks the closed form and most of the decimals numerically.
- The worked example with d = 3/4.
- That the set of quotients is not empty in every nonzero space.
- The consequence for L₁ spaces that contain three unit vectors with disjoint supports.
- The explanation of what the constant measures, and all results credited to others, except the lower
  bound for ℓ₁², which is proved again.
- Novelty, credit and the text itself.
