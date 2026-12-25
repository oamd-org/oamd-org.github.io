# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Operator norm, unital 2-positive maps, the matrix Γ, the hypotheses on A, X, Y, Φ (Section 1) | [OAMD.Wielandt.opNorm](lean/Main.lean#L545) (line 545), [OAMD.Wielandt.IsUnitalTwoPositive](lean/Main.lean#L548) (line 548), [OAMD.Wielandt.Gam](lean/Main.lean#L554) (line 554), [OAMD.Wielandt.Admissible](lean/Main.lean#L558) (line 558) |
| The set of all norms and the set of all numbers \|⟨Γu,u⟩\| (Section 2) | [OAMD.Wielandt.normValues](lean/Main.lean#L838) (line 838), [OAMD.Wielandt.radiusValues](lean/Main.lean#L844) (line 844) |
| The two constants (Theorems 1 and 2), and the same as functions of q | [OAMD.Wielandt.sharpNorm](lean/Main.lean#L851) (line 851), [OAMD.Wielandt.sharpRadius](lean/Main.lean#L856) (line 856), [OAMD.Wielandt.cN](lean/Main.lean#L393) (line 393), [OAMD.Wielandt.cK](lean/Main.lean#L396) (line 396) |
| **Theorem 1**: the largest norm | [OAMD.Wielandt.norm_sharp](lean/Main.lean#L884) (line 884) |
| **Theorem 2**: the largest value of \|⟨Γu,u⟩\| | [OAMD.Wielandt.radius_sharp](lean/Main.lean#L933) (line 933) |
| Theorem 2: −c ≤ ½(Γ+Γ\*) ≤ c | [OAMD.Wielandt.real_part_bound](lean/Main.lean#L1016) (line 1016) |
| Theorem 2: the upper bound for the real part is attained | [OAMD.Wielandt.ex_radius](lean/Main.lean#L918) (line 918) |
| **Corollary (a)**, in the form M+m ≤ (1+√5)√(mM) | [OAMD.Wielandt.lin_norm_iff](lean/Main.lean#L976) (line 976) |
| **Corollary (b)** for ½(Γ+Γ\*), in the form M+m ≤ 4√(mM) | [OAMD.Wielandt.lin_real_part_iff](lean/Main.lean#L987) (line 987) |
| **Theorem 3**: partial isometries | [OAMD.Wielandt.partial_isometries_unbounded](lean/Main.lean#L1052) (line 1052) |
| The example of Section 3 | [OAMD.Wielandt.B3](lean/Main.lean#L1144) (line 1144), [OAMD.Wielandt.example_integer](lean/Main.lean#L1148) (line 1148) |
| Step 0: reduction to blocks | [OAMD.Wielandt.two_pos_apply](lean/Main.lean#L567) (line 567), [OAMD.Wielandt.admissible_blocks](lean/Main.lean#L574) (line 574) |
| Step 1: B⁻¹ ≤ m+M−B, and the bound for S (multiplied by 2q−P on both sides) | [OAMD.Wielandt.inv_le](lean/Main.lean#L55) (line 55), [OAMD.Wielandt.schur_bound](lean/Main.lean#L76) (line 76) |
| Step 2: from S to Γ, as identities between matrix products | [OAMD.Wielandt.norm_identity](lean/Main.lean#L126) (line 126), [OAMD.Wielandt.num_identity](lean/Main.lean#L143) (line 143), [OAMD.Wielandt.key_norm](lean/Main.lean#L176) (line 176), [OAMD.Wielandt.key_num](lean/Main.lean#L225) (line 225) |
| Step 3: the four squares | [OAMD.Wielandt.Npoly_small](lean/Main.lean#L330) (line 330), [OAMD.Wielandt.Npoly_large](lean/Main.lean#L346) (line 346), [OAMD.Wielandt.Kpoly_small](lean/Main.lean#L362) (line 362), [OAMD.Wielandt.Kpoly_large](lean/Main.lean#L378) (line 378) |
| Upper bounds for blocks, with mM = 1 and in general | [OAMD.Wielandt.blocks_normalised](lean/Main.lean#L420) (line 420), [OAMD.Wielandt.blocks_bound](lean/Main.lean#L495) (line 495) |
| A quadratic inequality gives m ≤ B ≤ M (Section 5) | [OAMD.Wielandt.bounds_of_W](lean/Main.lean#L304) (line 304) |
| The three extremal matrices (Section 5) | [OAMD.Wielandt.ex_small](lean/Main.lean#L738) (line 738), [OAMD.Wielandt.ex_norm_large](lean/Main.lean#L761) (line 761), [OAMD.Wielandt.ex_num_large](lean/Main.lean#L808) (line 808) |
| Maps of the form T₁\*ZT₁ + T₂\*ZT₂ are 2-positive (Section 6) | [OAMD.Wielandt.kraus_two_pos](lean/Main.lean#L1043) (line 1043) |

## How to read the formal statements

- All matrices are complex and finite. The index sets of A, of the columns of X and Y, and of the values of Φ are arbitrary finite types, so all sizes are covered.
  X and Y have the same shape, because Φ is applied to X\*AY and to Y\*AX.
- `Admissible` says that A − m and M − A are positive semidefinite, X\*X = 1, Y\*Y = 1, X\*Y = 0, and Φ is linear, unital and 2-positive. Unital is a separate condition, Φ(1) = 1. It is part of every
  main theorem, also of Theorem 3. X and Y have one row for each row of A and one column for each index of the matrices on which Φ acts. The size condition N ≥ 2n of the paper
  is not written out, because it follows from the three equations for X and Y. The inverses in Γ are
  Lean's matrix inverses. Under these hypotheses the matrices are invertible, so this is the ordinary inverse. Theorem 3 states invertibility explicitly.
- `norm_sharp` and `radius_sharp` say that the constant is the greatest element of the set of all values. This includes that it is attained, so the statements
  are not vacuous.
- In the main theorems m < M. The size 0 is allowed for the index sets. It adds only the value 0 to the set of norms, and no value to the set in Theorem 2.
- In all three extremal examples Lean uses four coordinates for A and two columns for each of X and Y. Compared with Section 5, extra uncoupled coordinates with diagonal entry √(mM) are added:
  one for each of X and Y in case (a), and one for Y in cases (b) and (c).
- `lean/Audit.lean` restates Theorems 1 and 3, the numerical radius part of Theorem 2, the two-sided bound and both parts of the corollary without the definitions of this study, and derives them from the declarations above.
  That the upper bound for the real part is attained is stated only in `ex_radius` in `lean/Main.lean`.

## What Lean does not check

- The case of operators on Hilbert spaces. It is in the written proof only.
- The statement for ½\|Γ+Γ\*\|, inequality (3.9) of the source. It follows from the two-sided bound by the short remark in Section 7.
- The remark at the end of Section 6 on maps that are not unital.
- The two remarks in Section 9: partial isometries with Φ(X\*X) = Φ(Y\*Y) = 1, and the best constants for prescribed n and k.
- That a 2×2 matrix A is enough up to the threshold. Lean uses the same example with two extra coordinates.
- The translation of the thresholds into M/m, that is, the numbers 8.352… and 13.928…, and the table in Section 2.
- The interpretation of Γ through predictions, and the exact value of the norm in Section 3. Lean checks the matrix Γ and its action on one vector.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
