# Theorem correspondence

The main statement
is a maximum in the actual analytic class, not only an upper estimate.
The first example in lean/Audit.lean writes out every assumption,
Taylor expansion, optimization parameter and the piecewise result.

| Derivation | Lean declaration | Scope |
|---|---|---|
| Main statement and formula below −2 | [OAMD.Complete.allNegative](lean/Main.lean#L1894) | Full maximum for every nonpositive real parameter |
| Starlikeness, coefficient bound, attainment | [OAMD.Schur.mainResult](lean/Main.lean#L1154) | Constant maximum on the closed interval from −2 to zero |
| Comparison with the proposed formula | [OAMD.Schur.gap](lean/Main.lean#L1189), [OAMD.Schur.exampleGap](lean/Main.lean#L1203) | Strict discrepancy on (−2, 0) excluding −1, −1/2 and −1/3, and the explicit example |
| Inverting the differential expression | [OAMD.Inverse.realize](lean/Main.lean#L1755) | Every normalized holomorphic input with positive real part occurs for alpha below −2 |
| The determinant in the new disk variables | [OAMD.Lift.identity](lean/Main.lean#L1440), [OAMD.Lift.taylorUpper](lean/Main.lean#L1475) | Exact coefficient reduction and upper bound without real-phase assumptions |
| The determinant in the new disk variables | [OAMD.Outer.sharp](lean/Main.lean#L97) | Both printed real branches and the optimizer |
| From the unit circle to the closed disk | [OAMD.Disk.transfer](lean/Main.lean#L173), [OAMD.Disk.upper](lean/Main.lean#L198), [OAMD.Disk.edge](lean/Main.lean#L208) | Complex disk bounds including the extra Schur variable |
| Why complex phases cannot improve the answer | [OAMD.Joint.greatest](lean/Main.lean#L468) | Sharp Schur maximum across both sign regimes |
| Reconstruction and final maximum | [OAMD.Complete.obtainMap](lean/Main.lean#L1845), [OAMD.Complete.witness](lean/Main.lean#L1872), [OAMD.Complete.sharp](lean/Main.lean#L1884) | Disk data and analytic realization below −2. The maximum includes −2 via a separate witness |

The comparisons above concern only the stated formulas and the class
with nonzero denominators on the punctured disk. The explanation of
the two impossible choices, bibliography and novelty assessment are
written observations.

Complete.allNegative checks the maximum in quadratic form. Outer.sharp
compares the two numerators. Identifying that maximum with the proposed
supremum below −2 requires dividing by the positive denominator and
using the maximizing argument of the minus branch. This last identification
and comparison to the printed formulas are prose in this package.
Schur.diskIdentity is a supporting polynomial identity at line 640.

The remarks on classical coefficient bounds and on the positive range are
written observations. Lean does not check them.
