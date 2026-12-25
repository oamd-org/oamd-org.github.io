# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Black vertices, zero forcing sets, the number Z (Section 1) | [OAMD.CylinderPowers.Black](lean/Main.lean#L22) (line 22), [OAMD.CylinderPowers.IsZF](lean/Main.lean#L27) (line 27), [OAMD.CylinderPowers.zeroForcingNumber](lean/Main.lean#L29) (line 29) |
| The k-th power, defined through walks of length at most k (Section 1) | [OAMD.CylinderPowers.power](lean/Main.lean#L33) (line 33) |
| The cycle on the residues modulo ℓ, and the k-th power of the cylinder | [OAMD.CylinderPowers.cyc](lean/Main.lean#L1517) (line 1517), [OAMD.CylinderPowers.cylPower](lean/Main.lean#L1522) (line 1522) |
| The row distance ρ and the circular distance δ (Section 1) | [OAMD.CylinderPowers.rd](lean/Main.lean#L1367) (line 1367), [OAMD.CylinderPowers.cd](lean/Main.lean#L1056) (line 1056) |
| Neighbours in the power are different vertices with ρ + δ ≤ k (Section 1) | [OAMD.CylinderPowers.cylPower_adj](lean/Main.lean#L1631) (line 1631) |
| Lemma 1, for a matrix that factors through a space of dimension R | [OAMD.CylinderPowers.rank_bound](lean/Main.lean#L39) (line 39), [OAMD.CylinderPowers.rank_bound'](lean/Main.lean#L607) (line 607) |
| Upper bounds, items 1, 2 and 3 of Section 5 | [OAMD.CylinderPowers.upper_rows](lean/Main.lean#L1647) (line 1647), [OAMD.CylinderPowers.upper_cols](lean/Main.lean#L1682) (line 1682), [OAMD.CylinderPowers.upper_arc](lean/Main.lean#L1723) (line 1723) |
| Lemma 2: the maps L, the polynomials p_r, and their existence (Sections 6 and 9) | [OAMD.CylinderPowers.Lin](lean/Main.lean#L87) (line 87), [OAMD.CylinderPowers.gs](lean/Main.lean#L100) (line 100), [OAMD.CylinderPowers.Good](lean/Main.lean#L184) (line 184), [OAMD.CylinderPowers.exists_good](lean/Main.lean#L475) (line 475) |
| Lemma 2: the values that are zero | [OAMD.CylinderPowers.Good.zero'](lean/Main.lean#L597) (line 597) |
| The functions z_j, which are independent (Section 6) | [OAMD.CylinderPowers.zz](lean/Main.lean#L901) (line 901), [OAMD.CylinderPowers.zz_li](lean/Main.lean#L951) (line 951) |
| The operator J, and E_R in the form V^s S^(−s) P(S) (Section 6) | [OAMD.CylinderPowers.opJ](lean/Main.lean#L889) (line 889), [OAMD.CylinderPowers.opP](lean/Main.lean#L895) (line 895) |
| (F1) | [OAMD.CylinderPowers.opJ_zz](lean/Main.lean#L907) (line 907), [OAMD.CylinderPowers.opP_zz](lean/Main.lean#L918) (line 918) |
| (F2), for powers of J applied to E | [OAMD.CylinderPowers.opJ_opP](lean/Main.lean#L928) (line 928), [OAMD.CylinderPowers.opJ_pow](lean/Main.lean#L1044) (line 1044) |
| (F4), and the zero entries of J^j E | [OAMD.CylinderPowers.ent_zero](lean/Main.lean#L1067) (line 1067), [OAMD.CylinderPowers.ent_far](lean/Main.lean#L1185) (line 1185) |
| (F5) and (F6) | [OAMD.CylinderPowers.ent_one](lean/Main.lean#L1084) (line 1084), [OAMD.CylinderPowers.ent_two](lean/Main.lean#L1100) (line 1100) |
| (F7) | [OAMD.CylinderPowers.Q0_coeff](lean/Main.lean#L981) (line 981), [OAMD.CylinderPowers.ent_band](lean/Main.lean#L1171) (line 1171) |
| The entries of J^j E at distance exactly e + j, with the case 2δ = ℓ (Section 7) | [OAMD.CylinderPowers.ent_edge](lean/Main.lean#L1124) (line 1124) |
| The space W, invariant under J, contains the image of E (Section 6) | [OAMD.CylinderPowers.Wsp](lean/Main.lean#L1213) (line 1213), [OAMD.CylinderPowers.Wsp_E](lean/Main.lean#L1219) (line 1219), [OAMD.CylinderPowers.Wsp_J](lean/Main.lean#L1241) (line 1241) |
| Lemma 3 | [OAMD.CylinderPowers.ker_ge](lean/Main.lean#L1273) (line 1273) |
| The product Φ, its expansion, and its nonzero coefficients (Section 7) | [OAMD.CylinderPowers.Phi](lean/Main.lean#L496) (line 496), [OAMD.CylinderPowers.Phi_eq](lean/Main.lean#L542) (line 542), [OAMD.CylinderPowers.qb_ne_zero](lean/Main.lean#L570) (line 570) |
| Lemma 4, first and second step, and the bound | [OAMD.CylinderPowers.ker_fac_le](lean/Main.lean#L744) (line 744), [OAMD.CylinderPowers.Th_full](lean/Main.lean#L703) (line 703), [OAMD.CylinderPowers.rank_main](lean/Main.lean#L803) (line 803) |
| The pattern of the matrix M for a suitable c (Section 7) | [OAMD.CylinderPowers.cyl_pattern](lean/Main.lean#L1376) (line 1376) |
| The lower bound Z ≥ 2be + q·min(2b, D) | [OAMD.CylinderPowers.cyl_lower](lean/Main.lean#L1439) (line 1439) |
| **Theorem, part (a)** | [OAMD.CylinderPowers.zeroForcingNumber_cylPower](lean/Main.lean#L1795) (line 1795) |
| **Theorem, part (b)** | [OAMD.CylinderPowers.zeroForcingNumber_cylPower_large](lean/Main.lean#L1819) (line 1819) |
| **Theorem, part (c)**. That the power is complete is shown inside the proof. | [OAMD.CylinderPowers.zeroForcingNumber_cylPower_complete](lean/Main.lean#L1833) (line 1833) |
| All values of the Theorem as one statement in Mathlib notions | [audit_cylinder](lean/Audit.lean#L54) (line 54 of `lean/Audit.lean`) |

## How to read the formal statements

- The vertices are pairs (r, t) with r < b and t a residue modulo l. The letter l in Lean is ℓ in the text.
- `Black` is the smallest set of vertices that contains the starting set and is closed under the move. The text describes the game move by move. For a
  finite graph the two descriptions agree.
- `zeroForcingNumber` is the smallest size of a finite starting set that turns everything black.
- Part (b) is stated with subtraction of natural numbers. Under its hypotheses no subtraction is cut off at zero, because k ≤ b − 2 + ⌊ℓ/2⌋ gives ℓ + 2b − 2 − 2k ≥ 2.
- The letters k' and e in `cyl_lower` are q and e in the text.
- `lean/Audit.lean` states all values of the Theorem with Mathlib notions only. It uses the graph distance, and it describes zero forcing sets through vertex sets that are
  closed under the move. It then derives the statement from the declarations above. It also checks that every vertex of the cycle has exactly two different neighbours,
  and that the formula gives min(2b, ℓ) for k = 1 and b ≥ 2, and 2k for b = 1 and ℓ ≥ 2k + 1.

## What Lean does not check

- The Corollary on complex matrices. It is a written proof. Lean contains the matrix M only inside the proof of the lower bound.
- The two examples in Section 3, and the remarks on tori in Section 11.
- The counting bound of Section 8 with its computed cases, and how the value for long circles follows from the theorem of Kim, Kim and Lee.
- The sentences that describe how the value grows with k.
- The search over small cylinders and the matrix computations. The program `tests/check.py` does them.
- Novelty, credit and the text itself.
