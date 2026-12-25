# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Systems of m linear inequalities, polytope, barrier, centre, norm (Section 1) | [OAMD.PolytopeLine.LinSystem](lean/Main.lean#L444) (line 444), [OAMD.PolytopeLine.LinSystem.slack](lean/Main.lean#L452) (line 452), [OAMD.PolytopeLine.LinSystem.F](lean/Main.lean#L455) (line 455), [OAMD.PolytopeLine.LinSystem.barrier](lean/Main.lean#L458) (line 458), [OAMD.PolytopeLine.LinSystem.IsAnalyticCenter](lean/Main.lean#L461) (line 461), [OAMD.PolytopeLine.LinSystem.hess](lean/Main.lean#L465) (line 465) |
| Quadratic objective, one run of the method, guarantee over all dimensions (Section 1) | [OAMD.PolytopeLine.Quad](lean/Main.lean#L470) (line 470), [OAMD.PolytopeLine.IsRun](lean/Main.lean#L481) (line 481), [OAMD.PolytopeLine.Guarantee](lean/Main.lean#L491) (line 491) |
| The norm is the second derivative of the barrier along lines | [OAMD.PolytopeLine.barrier_second_deriv](lean/Main.lean#L585) (line 585) |
| The function φ_k (Section 2) | [OAMD.PolytopeLine.X](lean/Main.lean#L210) (line 210), [OAMD.PolytopeLine.φ](lean/Main.lean#L212) (line 212) |
| The normalised gradients add up to zero (Section 4, Step 0) | [OAMD.PolytopeLine.sum_al](lean/Main.lean#L564) (line 564) |
| The two ellipsoids (Section 4, Step 0) | [OAMD.PolytopeLine.inner](lean/Main.lean#L649) (line 649), [OAMD.PolytopeLine.outer](lean/Main.lean#L625) (line 625) |
| The numbers p, b, δ (Section 4, Step 1) | [OAMD.PolytopeLine.pb_alg](lean/Main.lean#L250) (line 250), [OAMD.PolytopeLine.pb_facts](lean/Main.lean#L338) (line 338) |
| The line lemma for linear inequalities (Section 4, Step 2) | [OAMD.PolytopeLine.line_lemma](lean/Main.lean#L672) (line 672), [OAMD.PolytopeLine.line_feasible](lean/Main.lean#L710) (line 710) |
| Optimality conditions of the trust-region step (Section 4, Step 3) | [OAMD.PolytopeLine.trs](lean/Main.lean#L54) (line 54) |
| Section 4, Step 4 | [OAMD.PolytopeLine.scalar_lower](lean/Main.lean#L358) (line 358) |
| **Theorem 1**: every α with 0 ≤ α ≤ φ_k(w) on [0,1] is a valid guarantee for k+1 linear inequalities, k ≥ 2 | [OAMD.PolytopeLine.lower_bound](lean/Main.lean#L740) (line 740) |
| φ_k has a minimum on [0,1] | [OAMD.PolytopeLine.exists_min](lean/Main.lean#L1282) (line 1282) |
| The planar systems, their centre and norm (Section 5, Steps 1 and 2) | [OAMD.PolytopeLine.exS](lean/Main.lean#L842) (line 842), [OAMD.PolytopeLine.exq](lean/Main.lean#L847) (line 847), [OAMD.PolytopeLine.ex_center](lean/Main.lean#L878) (line 878), [OAMD.PolytopeLine.ex_hess](lean/Main.lean#L894) (line 894) |
| Section 5, Steps 3 and 4 | [OAMD.PolytopeLine.upper_core](lean/Main.lean#L904) (line 904) |
| **Theorem 2**: the upper bound for m = j+3 ≥ 4 | [OAMD.PolytopeLine.upper_bound](lean/Main.lean#L1033) (line 1033) |
| The function h, its bounds and its minimum (Section 7) | [OAMD.PolytopeLine.hlim](lean/Main.lean#L1070) (line 1070), [OAMD.PolytopeLine.hlim_lt](lean/Main.lean#L1077) (line 1077), [OAMD.PolytopeLine.hlim_gt](lean/Main.lean#L1083) (line 1083), [OAMD.PolytopeLine.hlim_min](lean/Main.lean#L1101) (line 1101) |
| The lower bound kκ/((k+1)(k²+1)) (Section 7) | [OAMD.PolytopeLine.lower_explicit](lean/Main.lean#L1121) (line 1121) |
| **Theorem 3**: the limit, with 1.7345 < κ < 1.7346 | [OAMD.PolytopeLine.limit_exact](lean/Main.lean#L1164) (line 1164) |
| For m = 4, 0.1495 is a valid guarantee and 0.1564 is not | [OAMD.PolytopeLine.four_inequalities](lean/Main.lean#L1292) (line 1292) |
| Theorem 1 with vectors and matrices, without the definitions above | [OAMD.PolytopeLineAudit.audit_lower](lean/Audit.lean#L79) (line 79) |
| Theorem 2 with vectors and matrices | [OAMD.PolytopeLineAudit.audit_upper](lean/Audit.lean#L86) (line 86) |
| Theorem 3 with vectors and matrices | [OAMD.PolytopeLineAudit.audit_limit](lean/Audit.lean#L96) (line 96) |
| The statement for m = 4 with vectors and matrices | [OAMD.PolytopeLineAudit.audit_four](lean/Audit.lean#L104) (line 104) |

## How to read the formal statements

- The vectors c_i and b, the numbers d_i and the symmetric matrix A are arbitrary. `Audit.lean` states everything again without the definitions of `Main.lean`, and proves that the two versions are
  equivalent (`spec_iff`). It defines the norm yᵀHy as the second derivative of the barrier along a line.
- m counts the inequalities and is stored in the type `Fin m`. In most lemmas m is written as k + 1 or j + 3. The dimension n is quantified inside `Guarantee`, so one constant has to work for all n.
- A run includes the hypotheses that the region is bounded and that the centre is strictly feasible and minimises the barrier. The minimisers are
  arbitrary, so ties are covered. If the trust-region solution is the centre, the line is a point and the output is the centre.
- The guarantee is stated for a minimum point and a maximum point of q on the region. They exist because that set is compact. This existence is
  not proved in Lean and is not needed there.
- In Theorem 3, α(m) is `sSup {α | Guarantee m α}`, the supremum of all valid guarantees. The proof shows that this set is nonempty for m ≥ 3 and bounded above for large m, so the supremum is genuine there.
- The statements are not empty. `audit_four` shows for m = 4 that some constants are valid and others are not.
- The scalar lemmas `X_facts` to `pb_facts` and `scalar_lower`, and the lemmas `quad_near` and `trs`, are taken from the Lean files of OAMD-2026-0045, where k is the number of quadratic constraints.

## What Lean does not check

- That the centre is unique and H is positive definite (Section 1). The Lean statements hold for every centre, and the proofs do not use this.
- That a largest valid α exists (Section 1). In Lean, α(m) is a supremum.
- The two remarks: "Why m − 1?" in Section 4, and the one on redundant inequalities in Section 5.
- All of Section 6: the exact guarantee without the line search, and the bound 1/3 for m = 3.
- The worked example. The program `tests/check.py` checks it and the triangle of Section 6 in exact arithmetic. For the extreme values on the region it uses the corners and random points. The proof is in Section 5.
- The uniqueness of the trust-region solution in Section 5.
- The table of values in Section 2, the gaps in Section 10 and the numerical search on the triangle. The program computes them in floating point.
- That the formal definitions match the wording of the text. AI systems compared them. No human has.
- Novelty, credit and the text itself.
