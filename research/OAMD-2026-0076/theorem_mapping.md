# What Lean checks

Lean checks Theorem 1 and the Addition on complex symmetric matrices, and nothing else. Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Black vertices, zero forcing sets, the number Z (Section 1) | [OAMD.GraphPathPowers.Black](lean/Main.lean#L35) (line 35), [OAMD.GraphPathPowers.IsZF](lean/Main.lean#L41) (line 41), [OAMD.GraphPathPowers.zeroForcingNumber](lean/Main.lean#L44) (line 44) |
| The k-th power, defined through walks of length at most k (Section 1) | [OAMD.GraphPathPowers.power](lean/Main.lean#L48) (line 48) |
| The k-th power of H □ P_ℓ | [OAMD.GraphPathPowers.graphPathPower](lean/Main.lean#L1288) (line 1288) |
| Neighbours in this power are different vertices with d(u,w) plus the difference of the layers at most k (Section 1) | [OAMD.GraphPathPowers.td](lean/Main.lean#L933) (line 933), [OAMD.GraphPathPowers.walk_box](lean/Main.lean#L964) (line 964), [OAMD.GraphPathPowers.graphPathPower_adj](lean/Main.lean#L1291) (line 1291) |
| Lemma 1, for a matrix that factors through a space with a given number of coordinates | [OAMD.GraphPathPowers.rank_bound](lean/Main.lean#L54) (line 54) |
| Lemma 1 as a bound for the dimension of the kernel | [OAMD.GraphPathPowers.ker_le](lean/Main.lean#L1365) (line 1365) |
| The upper bound (Section 5) | [OAMD.GraphPathPowers.upper](lean/Main.lean#L1310) (line 1310) |
| Lemma 2: the map F, its derivative, and the matrix B | [OAMD.GraphPathPowers.Fmap](lean/Main.lean#L731) (line 731), [OAMD.GraphPathPowers.Fmap_contDiff](lean/Main.lean#L734) (line 734), [OAMD.GraphPathPowers.Fmap_injective](lean/Main.lean#L752) (line 752), [OAMD.GraphPathPowers.exists_root](lean/Main.lean#L795) (line 795) |
| Lemma 3 | [OAMD.GraphPathPowers.pow_zero_of](lean/Main.lean#L884) (line 884), [OAMD.GraphPathPowers.pow_ne_zero_of](lean/Main.lean#L923) (line 923) |
| Lemma 4 for z = 0, and Section 9 | [OAMD.GraphPathPowers.Lin](lean/Main.lean#L102) (line 102), [OAMD.GraphPathPowers.gs](lean/Main.lean#L115) (line 115), [OAMD.GraphPathPowers.Good](lean/Main.lean#L199) (line 199), [OAMD.GraphPathPowers.exists_good](lean/Main.lean#L490) (line 490) |
| Lemma 4: the maps L_z and the rule for y^ℓ | [OAMD.GraphPathPowers.Fs](lean/Main.lean#L608) (line 608), [OAMD.GraphPathPowers.per](lean/Main.lean#L638) (line 638), [OAMD.GraphPathPowers.per_shift](lean/Main.lean#L640) (line 640), [OAMD.GraphPathPowers.Fs_shift](lean/Main.lean#L621) (line 621) |
| Lemma 4: the nonzero values for small z, and continuity at z = 0 | [OAMD.GraphPathPowers.good_near](lean/Main.lean#L704) (line 704), [OAMD.GraphPathPowers.gs_cont'](lean/Main.lean#L674) (line 674) |
| Lemma 4: the values that are zero | [OAMD.GraphPathPowers.orth_zero](lean/Main.lean#L984) (line 984) |
| The product Φ, its expansion, and its nonzero coefficients (Section 7) | [OAMD.GraphPathPowers.Phi](lean/Main.lean#L511) (line 511), [OAMD.GraphPathPowers.Phi_eq](lean/Main.lean#L557) (line 557), [OAMD.GraphPathPowers.qb_ne_zero](lean/Main.lean#L585) (line 585) |
| The entries of the matrix M (Section 7) | [OAMD.GraphPathPowers.ent](lean/Main.lean#L1001) (line 1001) |
| The pattern: entries at distance more than k, and at most k | [OAMD.GraphPathPowers.ent_far](lean/Main.lean#L1025) (line 1025), [OAMD.GraphPathPowers.ent_near](lean/Main.lean#L1038) (line 1038) |
| The map E and its rules (Section 7) | [OAMD.GraphPathPowers.Ev](lean/Main.lean#L1101) (line 1101), [OAMD.GraphPathPowers.Ev_C_mul](lean/Main.lean#L1110) (line 1110), [OAMD.GraphPathPowers.Ev_kill](lean/Main.lean#L1117) (line 1117), [OAMD.GraphPathPowers.Ev_entry](lean/Main.lean#L1158) (line 1158) |
| The product ΦΦ' | [OAMD.GraphPathPowers.Phi_full](lean/Main.lean#L1125) (line 1125) |
| Division by Φ' and the factorisation of M through n(ℓ − k) coordinates | [OAMD.GraphPathPowers.Ev_mod](lean/Main.lean#L1183) (line 1183), [OAMD.GraphPathPowers.Ev_expand](lean/Main.lean#L1176) (line 1176), [OAMD.GraphPathPowers.fac](lean/Main.lean#L1211) (line 1211) |
| M is symmetric | [OAMD.GraphPathPowers.ent_symm](lean/Main.lean#L1229) (line 1229) |
| One matrix with the pattern, the factorisation and the symmetry | [OAMD.GraphPathPowers.core](lean/Main.lean#L1248) (line 1248) |
| The lower bound Z ≥ kn | [OAMD.GraphPathPowers.lower](lean/Main.lean#L1295) (line 1295) |
| **Theorem 1** | [OAMD.GraphPathPowers.zeroForcingNumber_graphPathPower](lean/Main.lean#L1352) (line 1352) |
| **Addition (matrices)** | [OAMD.GraphPathPowers.HasPattern](lean/Main.lean#L1362) (line 1362), [OAMD.GraphPathPowers.maxNullity_graphPathPower](lean/Main.lean#L1395) (line 1395) |
| Theorem 1 in Mathlib notions | [audit_theorem1](lean/Audit.lean#L23) (line 23 of `lean/Audit.lean`) |
| The Addition in Mathlib notions | [audit_kernel](lean/Audit.lean#L53) (line 53 of `lean/Audit.lean`) |

## How to read the formal statements

- The vertices are pairs (u, t) with u in V and t < l. The letter l in Lean is ℓ in the text, and `Fintype.card V` is n. The case n = 0, which the text leaves out, is included and gives 0.
- H is any `SimpleGraph` on a finite type. It need not be connected. Distances are expressed through walks: H has a walk from u to w that is short enough.
- `Black` is the smallest set of vertices that contains the starting set and is closed under the move. The text describes the game move by move. For a
  finite graph the two descriptions agree.
- `zeroForcingNumber` is the smallest size of a finite starting set that turns everything black.
- The rank of M does not appear in Lean. `core` gives M as a product of two matrices that meet in n(l − k) coordinates, and `lower` uses this directly.
- `HasPattern` says that the entries outside the diagonal are nonzero exactly between neighbours. The diagonal is free. `maxNullity_graphPathPower` is an `IsGreatest` statement: the number is reached by a symmetric matrix and never exceeded.
- `lean/Audit.lean` states both results with Mathlib notions only. It uses the extended distance `SimpleGraph.edist`, which is infinite between different components, and it describes zero forcing sets through vertex sets that are
  closed under the move. It then derives the statements from the declarations above. It also contains the number 6 for the triangle and for three separate points, with ℓ = 4 and k = 2.

## What Lean does not check

- **Theorem 2 on boxes, with its real symmetric matrices.** It is a written proof (Section 8).
- The remarks on the hypotheses in Section 2, and the description of the moves in Section 3.
- The comparison with simpler arguments in Section 10 and its computed cases.
- The complete searches. The programs `tests/check.py` and `tests/bounds.py` do them.
- Novelty, credit and the text itself.
