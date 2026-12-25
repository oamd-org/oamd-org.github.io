# Theorem correspondence

The first example in lean/Audit.lean states part (a) without using any definition of the study.
The second does the same for part (b), and the third for the case n = 2, α < −1.
In Lean, `a` is the parameter α, and the coefficients are `p.coeff k` for a power series `p` of `f` at the origin.

| Claim in the paper | Lean declaration | Scope |
|---|---|---|
| Theorem, part (a) | [OAMD.Gap.coefficientDisk](lean/Main.lean#L893) | Equality of sets, for all real α ≤ 0 and all n ≥ 1 |
| Theorem, part (b) | [OAMD.Gap.unique](lean/Main.lean#L1123) | At most one function for each boundary value. Existence is part (a) |
| Kazantsev's hypothesis | [OAMD.Gap.hypothesis](lean/Main.lean#L936) | For α < −1, the maximum of the modulus of the third coefficient when the second is zero |
| The class M_α | [OAMD.Gap.J](lean/Main.lean#L146), [OAMD.Gap.Class](lean/Main.lean#L149) | The definition, with both denominators nonzero away from the origin |
| Step 1, the formula for J | [OAMD.Gap.rewriteJ](lean/Main.lean#L153) | J = P + α z P′/P |
| Lemma 1 | [OAMD.Gap.inclusion](lean/Main.lean#L175) | Every real α |
| Lemma 2, bound | [OAMD.Gap.leading](lean/Main.lean#L503) | The bound 2 |
| Lemma 2, equality | [OAMD.Gap.monomial](lean/Main.lean#L966) | The equality case, with the denominator cleared |
| Step 2 | [OAMD.Gap.pair](lean/Main.lean#L610), [OAMD.Gap.upper](lean/Main.lean#L691) | The functions G and K, and the bound for every real α |
| Lemma 3 | [OAMD.Gap.lift](lean/Main.lean#L722) | Membership in the class and all coefficients up to order n + 1 |
| Step 4 | [OAMD.Gap.inner](lean/Main.lean#L812) | The function p for −2 ≤ β ≤ 0 |
| Step 5, existence of p | [OAMD.Gap.outer](lean/Main.lean#L838) | The function p for β < −2, by a different argument |
| Step 6 | [OAMD.Gap.fromP](lean/Main.lean#L997), [OAMD.Gap.fromF](lean/Main.lean#L1049) | P determines f, and J determines P when nα < −2 |

The argument for Step 5 in Lean uses [OAMD.Gap.equation](lean/Main.lean#L357) for the differential equation and
[OAMD.Gap.positive](lean/Main.lean#L399) for the positive real part. These two results, and the other declarations before line 455, are taken from
the study OAMD-2026-0002.

Lean does not check:

- the integral formula for Q and Lemma 4 in the form given in the paper,
- part (c) of the theorem, that is, the explicit formulas for f, and Step 7,
- the worked example's formula for f (the radius 1/2 at n = 2, α = −3/2 is checked in lean/Audit.lean),
- the remarks on the second coefficient, the number 1/3, positive α and reciprocals,
- any statement about earlier literature.
