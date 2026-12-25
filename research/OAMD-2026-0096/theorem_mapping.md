# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. Names that begin with `DegreeSixLevels` are in the statement file
`lean/Audit.lean`. It defines h_j and critical points again from scratch and derives the main statements for them.

| Claim in the paper | Lean declaration |
|---|---|
| Definition of h_j by the recursion over the entries (Section 1, first rule of Step 2) | [OAMD.Levels.hom](lean/Main.lean#L36) (line 36), [DegreeSixLevels.h](lean/Audit.lean#L14) (line 14) |
| Critical point: zero derivative along every line with velocity orthogonal to x | [OAMD.Levels.Stationary](lean/Main.lean#L326) (line 326), [DegreeSixLevels.CriticalPoint](lean/Audit.lean#L41) (line 41) |
| A point of type (A,1,C): a < b < c, a rearrangement of the list, unit length, critical | [OAMD.Levels.Arranged](lean/Main.lean#L1125) (line 1125), [DegreeSixLevels.ThreeLevelPoint](lean/Audit.lean#L47) (line 47) |
| Step 1: critical exactly when h_5(z,x) = Lz at the three values (at unit length, with L = 6h_6(x)) | [OAMD.Levels.stationaryIff](lean/Main.lean#L404) (line 404), [OAMD.Levels.ofRows](lean/Main.lean#L347) (line 347), [OAMD.Levels.forced](lean/Main.lean#L367) (line 367) |
| Step 2: the second rule | [OAMD.Levels.peel](lean/Main.lean#L47) (line 47) |
| Step 2: from the three equations to H_3 = 0 and H_4 = L | [OAMD.Levels.balances](lean/Main.lean#L72) (line 72) |
| Step 2: from H_3 = 0 and H_5 = sH_4 to the three equations | [OAMD.Levels.rowsOfSolves](lean/Main.lean#L513) (line 513) |
| Step 3: Newton's identities for y, and formula (3) | [OAMD.Levels.newton](lean/Main.lean#L479) (line 479), [OAMD.Levels.cub_eq](lean/Main.lean#L631) (line 631), [OAMD.Levels.cubicZero](lean/Main.lean#L922) (line 922) |
| Step 4: H_4 > 0 when H_3 = 0 (used for c = 1), and L > 0 at critical points | [OAMD.Levels.n4_pos](lean/Main.lean#L690) (line 690), [OAMD.Levels.multiplierPos](lean/Main.lean#L412) (line 412) |
| Step 5: the signs of the slopes | [OAMD.Levels.rootSlopes](lean/Main.lean#L95) (line 95), [OAMD.Levels.slopeSigns](lean/Main.lean#L844) (line 844) |
| Step 6: Euler's formula and the relations (4) | [OAMD.Levels.eulerSum](lean/Main.lean#L139) (line 139), [OAMD.Levels.levelLaws](lean/Main.lean#L895) (line 895) |
| Section 5.1, the case σ > 0 | [OAMD.Levels.positiveTotal](lean/Main.lean#L934) (line 934) |
| Section 5.1, the case σ = 0 (by a lemma from OAMD-2026-0005) | [OAMD.Levels.zeroRigidity](lean/Main.lean#L167) (line 167) |
| Section 5.1, all cases, for multiplicities with C ≥ A+1 | [OAMD.Levels.shape](lean/Main.lean#L1016) (line 1016) |
| Section 5.2, the polynomial inequality for c = 1 | [OAMD.Levels.noSolution](lean/Main.lean#L973) (line 973) |
| Section 5.2, no point for C ≥ 4A+4 | [OAMD.Levels.upperBound](lean/Main.lean#L1048) (line 1048) |
| Section 5.3, H_3 increases with a and has a zero a(b) < 0 | [OAMD.Levels.cub_mono](lean/Main.lean#L634) (line 634), [OAMD.Levels.cub_root](lean/Main.lean#L663) (line 663) |
| Section 5.3, the formula at both ends | [OAMD.Levels.twoNodes](lean/Main.lean#L711) (line 711) |
| Section 5.3, a solution with a < 0 < b < 1 = c for A < C ≤ 4A+3 | [OAMD.Levels.existsLarge](lean/Main.lean#L732) (line 732) |
| Reflection and scaling to unit length | [OAMD.Levels.Solves.flip](lean/Main.lean#L536) (line 536), [OAMD.Levels.rowsScale](lean/Main.lean#L567) (line 567), [OAMD.Levels.realise](lean/Main.lean#L596) (line 596) |
| **Theorem 1** | [OAMD.Levels.classification](lean/Main.lean#L1140) (line 1140), [DegreeSixLevels.main](lean/Audit.lean#L67) (line 67) |
| **Theorem 2** | [OAMD.Levels.levels](lean/Main.lean#L1151) (line 1151), [DegreeSixLevels.position](lean/Audit.lean#L77) (line 77) |
| For A < C ≤ 4A+3 there is a point with a < 0 < b < c < −a (Theorems 1 and 2 together) | [DegreeSixLevels.existence](lean/Audit.lean#L84) (line 84) |

## How to read the formal statements

- A point is a list of real numbers. `ThreeLevelPoint A C a b c x` says that a < b < c, that x is a rearrangement of A copies of a, one b and C copies of c, that the
  squares of its entries add up to one, and that x is critical.
- Critical means: for every list of velocities v orthogonal to x, the function t ↦ h_6(x+tv) has derivative 0 at t = 0. The pairs in the definition are an entry
  of x together with its velocity.
- `main` has the hypotheses A ≥ 1 and C ≥ 1 for natural numbers A, C, and nothing else. `position` assumes A < C.
- An example at the end of `Audit.lean` derives from `main` that type (1,1,7) occurs and type (1,1,8) does not.
- `existsLarge` is stated for real A and C, where the multiplicities are only weights. In `shape` and `upperBound` the numbers A and C are declared as real too, but the
  hypothesis `blocks` makes them the actual multiplicities. For integers A and C one of C ≤ 4A+3 and C ≥ 4A+4 always holds, so the two statements leave no gap.

## What Lean does not check

- That the recursion for h_j gives the sum of all monomials. Two examples in `Audit.lean` show it for two variables in degrees two and six.
- That lines x+tv and curves on the sphere give the same notion of critical point (the chain rule).
- The uniqueness of a(b) and its continuity are not stated as separate theorems. They are used inside the proof of `existsLarge`. Lean does not use the limit a → −∞. It uses the value a = −(C+3), where H_3 is negative (`cub_root`).
- The short computation for σ = 0 in Section 5.1. Lean uses another proof of the same fact.
- The count of types for a given number of variables in Section 2, the numbers in Section 3, and all of Section 6.
- Uniqueness of the critical point, which we do not claim, and other degrees.
- Novelty, credit and the text itself.
