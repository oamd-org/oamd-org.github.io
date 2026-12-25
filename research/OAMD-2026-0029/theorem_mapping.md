# What Lean checks

In Lean, `a` is the parameter α, `μ` is λ, and the coefficients are `p.coeff 2` and `p.coeff 3` for a power series `p` of `f` at the origin.
"Maximum" means that the value is attained and is an upper bound. `lean/Audit.lean` restates every claim without the definitions of this study
and derives it from the declarations below.

| Claim in the paper | Lean declaration | Scope |
|---|---|---|
| The expression J and the classes M_α (d = 0) and, with a = 1−β and d = β/2, the classes of Question C | [OAMD.Mocanu.J](lean/Main.lean#L240) (line 240), [OAMD.Mocanu.Class](lean/Main.lean#L341) (line 341) | Written out from the definition, with f and f′ nonzero away from the origin |
| Theorem 1 | [OAMD.Mocanu.image](lean/Main.lean#L1055) (line 1055) | All real α |
| Theorem 2, equality in (9) | [OAMD.Mocanu.nineSharp](lean/Main.lean#L1764) (line 1764) | α < −1 and every s with 0 ≤ s ≤ min(2, −2/(1+α)) |
| Theorem 2, range of the modulus of a₂ | [OAMD.Mocanu.range](lean/Main.lean#L1750) (line 1750) | The modulus of a₂ and the modulus of (1+α)a₂ are at most 2, for every real α. All values in between occur by the previous row |
| Theorem 2, strict inequality | [OAMD.Mocanu.nineStrict](lean/Main.lean#L1795) (line 1795) | −1 < α < 0, α ≠ −1/2. The size of the gap is not stated in Lean |
| Theorem 3, γ₁ | [OAMD.Mocanu.logOne](lean/Main.lean#L1815) (line 1815) | Maximum of the modulus of a₂/2 for every α ≤ 0 |
| Theorem 3, γ₂ | [OAMD.Mocanu.logTwo](lean/Main.lean#L1849) (line 1849) | Maximum of the modulus of a₃/2 − a₂²/4 for every α ≤ 0 |
| Theorem 3, the bounds are too large between −2 and 0 | [OAMD.Mocanu.logStrict](lean/Main.lean#L1886) (line 1886) | α ≠ −1, −1/2 |
| Theorem 4 (a) | [OAMD.Mocanu.fsOuter](lean/Main.lean#L1629) (line 1629) | α ≤ −2, all complex λ |
| Theorem 4 (b) | [OAMD.Mocanu.fsInner](lean/Main.lean#L1658) (line 1658) | −1 ≤ α ≤ 0, all complex λ |
| Theorem 4 (c) | [OAMD.Mocanu.fsKoebe](lean/Main.lean#L1675) (line 1675) | −2 ≤ α ≤ 0, complex λ for which 3−4λ has modulus at least 1 |
| Theorem 4 (d) | [OAMD.Mocanu.fsMiddle](lean/Main.lean#L1686) (line 1686) | −2 < α < −1, real λ below the stated threshold |
| Theorem 5 (a) | [OAMD.Mocanu.ejtSharp](lean/Main.lean#L2078) (line 2078) | β ≤ 1, all complex λ |
| Theorem 5 (b) | [OAMD.Mocanu.ejtBeyond](lean/Main.lean#L2741) (line 2741) | 1 < β < 3/2. The bound is the maximum exactly when the modulus of 1−λ is at least m |
| In place of Theorem 5 (c): the bound is not reached | [OAMD.Mocanu.ejtBeyond](lean/Main.lean#L2741) (line 2741), [OAMD.Mocanu.ejtNot](lean/Main.lean#L2454) (line 2454) | 1 < β < 3/2 and modulus of 1−λ less than m. ejtBeyond says that m is not the greatest value, and by [OAMD.Mocanu.ejtUpper](lean/Main.lean#L2010) (line 2010) no value exceeds m. ejtNot is the case λ = 1. That the supremum is smaller is only written |
| Theorem 5, the bound is a maximum for all λ exactly when β ≤ 1 | [OAMD.Mocanu.filtration](lean/Main.lean#L2672) (line 2672) | β < 3/2 |
| Second worked example and end of Step 8 | [OAMD.Mocanu.ejtGap](lean/Main.lean#L2117) (line 2117) | 4/3 < β < 3/2, λ = 1: all values are at most 1, and m > 1 |
| Step 1, formula for J | [OAMD.Mocanu.rewriteJ](lean/Main.lean#L244) (line 244) |  |
| Lemma 1 | [OAMD.Mocanu.inclusion](lean/Main.lean#L531) (line 531) | Every real α |
| Step 2 | [OAMD.Mocanu.pairW](lean/Main.lean#L475) (line 475), [OAMD.Mocanu.coeffs](lean/Main.lean#L386) (line 386), [OAMD.Mocanu.body](lean/Main.lean#L521) (line 521), [OAMD.Mocanu.starBody](lean/Main.lean#L552) (line 552) | Formulas (1), (2), (4) |
| Step 3, solution of the linear equation | [OAMD.Mocanu.equation](lean/Main.lean#L669) (line 669) | α < −1 or α > 0 |
| Lemma 2 | [OAMD.Mocanu.zero](lean/Main.lean#L756) (line 756), [OAMD.Mocanu.vdisk](lean/Main.lean#L773) (line 773), [OAMD.Mocanu.vcontact](lean/Main.lean#L803) (line 803) |  |
| Lemma 3 | [OAMD.Mocanu.julia](lean/Main.lean#L822) (line 822) | A weaker inequality, 2b ≥ 1 + (1−c)/(4(1+c)), which is enough |
| Step 4 | [OAMD.Mocanu.realize](lean/Main.lean#L972) (line 972) | α ≤ −2 or α ≥ 0 |
| Lemma 4 | [OAMD.Mocanu.attain](lean/Main.lean#L1473) (line 1473), [OAMD.Mocanu.realpos](lean/Main.lean#L1116) (line 1116), [OAMD.Mocanu.twoContacts](lean/Main.lean#L1280) (line 1280) | The function T_c, the comparison on the real axis, and the case of two zeros |
| The functions z/(1−z)², z/(1−z²) and z/(1−z) | [OAMD.Mocanu.koebe](lean/Main.lean#L1513) (line 1513), [OAMD.Mocanu.root](lean/Main.lean#L1544) (line 1544), [OAMD.Mocanu.halfPlane](lean/Main.lean#L2682) (line 2682) | Membership in the class and the coefficients a₂, a₃. The closed formula is used only for z/(1−z) |
| Step 7, the claim | [OAMD.Mocanu.ordered](lean/Main.lean#L1910) (line 1910) | α > 0 |
| Step 8, Carathéodory's inequality, the rigid case of the Schwarz lemma, the growth of the recursion | [OAMD.Mocanu.carath](lean/Main.lean#L2238) (line 2238), [OAMD.Mocanu.rigid](lean/Main.lean#L2334) (line 2334), [OAMD.Mocanu.grow](lean/Main.lean#L2386) (line 2386) |  |

The first part of the file, up to line 338, is taken from the study OAMD-2026-0002, with changes of names. The code for the linear equation and the
first contact also goes back to that study and is extended here to α = −2 and α > 0.

## What Lean does not check

- Theorem 5 (c) as stated. Lean proves that no function reaches the value m. The compactness argument that makes the supremum smaller is only written.
  For 4/3 < β < 3/2 and λ = 1 the gap is checked.
- The size of the gap in Theorem 2, that is, the lower bound for the difference of the two sides.
- That a₂/2 and a₃/2 − a₂²/4 are the logarithmic coefficients of f.
- The formulas for J in the worked examples and the numerical values there.
- The lower and upper bound for the open window after Theorem 4, and the maximum 1/|1+2α| given there for some complex λ. In Lean, λ is real in Theorem 4 (d).
- That the formal definitions and the inequalities match the wording of the cited papers. AI systems compared them with the source. No human has.
- Any statement about earlier literature.
