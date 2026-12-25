# What Lean checks

In Lean, `a` is the parameter α. "F has the form 1 + F_p z^p + ⋯" is written as `F z = 1 + z^p * G z` with `G` analytic on the unit disk, so that F_p = G(0).
"f has the form z + O(z^(p+1))" is written as `f z = z + z^(p+1) * H z`. The expression J is compared with F at all z ≠ 0. At z = 0 both have the value 1 by convention.
"Maximum" means that the value is attained and is an upper bound. `lean/Audit.lean` restates every claim without the definitions of this study and derives it from the declarations below.

| Claim in the paper | Lean declaration | Scope |
|---|---|---|
| The expression J and the class M_α (with d = 0) | [OAMD.Gap.J](lean/Main.lean#L204) (line 204), [OAMD.Gap.Class](lean/Main.lean#L258) (line 258) | Written out from the definition, with f and f′ nonzero away from the origin and f′(0) = 1 |
| The classes C_p and M_α^p | [OAMD.Gap.InC](lean/Main.lean#L1416) (line 1416), [OAMD.Gap.InM](lean/Main.lean#L1420) (line 1420) | p is a natural number, and the theorems assume p ≠ 0 |
| Theorem A, (i) if and only if every F in C_p comes from some f in M_α^p | [OAMD.Gap.gapImage](lean/Main.lean#L1428) (line 1428) | All p ≥ 1, all real α |
| Theorem A, (i) if and only if (ii) | [OAMD.Gap.gapInside](lean/Main.lean#L1442) (line 1442) | All p ≥ 1, all real α |
| Theorem A, the expression of a function in M_α^p is in C_p | [OAMD.Gap.gapEasy](lean/Main.lean#L1455) (line 1455) | All p ≥ 1, all real α. With [OAMD.Gap.gapImage](lean/Main.lean#L1428) (line 1428) this gives (iii) |
| Theorem B (a) | [OAMD.Gap.maxLead](lean/Main.lean#L1467) (line 1467) | The maximum of the modulus of F_p is 2 times the modulus of 1+pα, for −2/p ≤ α ≤ 0 and f in M_α. The extremal function is not named |
| Theorem B (b) | [OAMD.Gap.small](lean/Main.lean#L1481) (line 1481) | −2/p < α < −2/(p+1), with f in M_α^p |
| Theorem B (c) | [OAMD.Gap.noBall](lean/Main.lean#L1497) (line 1497), [OAMD.Gap.notReached](lean/Main.lean#L1512) (line 1512) | −2/(p+1) < α < 0. The second one, with q = p+1, names the function (1+z^q)/(1−z^q) |
| Step 1, formula for J and construction of f | [OAMD.Gap.rewriteJ](lean/Main.lean#L207) (line 207), [OAMD.Gap.build](lean/Main.lean#L1044) (line 1044), [OAMD.Gap.make](lean/Main.lean#L1094) (line 1094), [OAMD.Gap.ofW](lean/Main.lean#L1106) (line 1106) | |
| Lemma 1 | [OAMD.Gap.inclusion](lean/Main.lean#L303) (line 303) | Every real α |
| Step 2, formula (1) and the bound | [OAMD.Gap.outer](lean/Main.lean#L1182) (line 1182), [OAMD.Gap.carath](lean/Main.lean#L620) (line 620) | f in M_α |
| Step 2, the extremal function | [OAMD.Gap.kazantsev](lean/Main.lean#L1321) (line 1321) | A function in M_α^p with F_p = 2(1+pα), for −2/p ≤ α ≤ 0. The proof uses the function with zf′/f = (1+z^p)/(1−z^p) |
| Step 2, the function that is missed | [OAMD.Gap.missed](lean/Main.lean#L1392) (line 1392) | −2/p < α < 0 |
| Step 3 | [OAMD.Gap.equation](lean/Main.lean#L769) (line 769), [OAMD.Gap.lift](lean/Main.lean#L803) (line 803) | −1/α < p. Lean solves an equation for (Q−1)/z^p instead of using the series for R |
| Lemma 2 | [OAMD.Gap.zero](lean/Main.lean#L433) (line 433), [OAMD.Gap.vdisk](lean/Main.lean#L450) (line 450), [OAMD.Gap.vcontact](lean/Main.lean#L480) (line 480), [OAMD.Gap.strip](lean/Main.lean#L819) (line 819), [OAMD.Gap.julia](lean/Main.lean#L833) (line 833), [OAMD.Gap.hit](lean/Main.lean#L909) (line 909) | |
| Step 5 | [OAMD.Gap.positiveA](lean/Main.lean#L988) (line 988), [OAMD.Gap.positiveB](lean/Main.lean#L1015) (line 1015), [OAMD.Gap.lead](lean/Main.lean#L974) (line 974) | |

The first part of the file, up to line 749, is a toolkit taken unchanged from the study OAMD-2026-0029.

## What Lean does not check

- The closed formula z(1−z^p)^(−2/p) for the extremal function in Theorem B (a).
- The worked example with α = −1.
- The remarks after Theorem B: the limits of ϱ, the reading for p = 1, the value α = −2/(p+1), and the description of the image for α = −1, which combines Theorem A and Theorem B (a).
- The remark on Kazantsev's Minimization Problem.
- The second derivation for α ≤ −2/p in "Prior work and credit", the direct argument for α = −1 and the reduction for functions of z^p.
- The example with |F′(0)| ≈ 0.541 under "What remains open", which rests on a numerical integration.
- That the formal definitions match the wording of the cited papers. AI systems compared them with the source. No human has.
- Any statement about earlier literature.
