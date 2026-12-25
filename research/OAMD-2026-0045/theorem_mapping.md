# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Systems of m convex quadratic inequalities, feasible set, barrier, centre, norm (Section 1) | [OAMD.DikinLine.QSystem](lean/Main.lean#L271) (line 271), [OAMD.DikinLine.QSystem.slack](lean/Main.lean#L282) (line 282), [OAMD.DikinLine.QSystem.F](lean/Main.lean#L285) (line 285), [OAMD.DikinLine.QSystem.barrier](lean/Main.lean#L288) (line 288), [OAMD.DikinLine.QSystem.IsAnalyticCenter](lean/Main.lean#L291) (line 291), [OAMD.DikinLine.QSystem.hess](lean/Main.lean#L295) (line 295) |
| Quadratic objective, one run of the method, guarantee over all dimensions (Section 1) | [OAMD.DikinLine.Quad](lean/Main.lean#L301) (line 301), [OAMD.DikinLine.IsRun](lean/Main.lean#L311) (line 311), [OAMD.DikinLine.Guarantee](lean/Main.lean#L321) (line 321) |
| The norm is the second derivative of the barrier along lines | [OAMD.DikinLine.barrier_second_deriv](lean/Main.lean#L1349) (line 1349) |
| The function φ_m (Section 2) | [OAMD.DikinLine.X](lean/Main.lean#L327) (line 327), [OAMD.DikinLine.φ](lean/Main.lean#L329) (line 329) |
| The two ellipsoids (Section 4, Step 0) | [OAMD.DikinLine.sum_al](lean/Main.lean#L379) (line 379), [OAMD.DikinLine.outer](lean/Main.lean#L422) (line 422), [OAMD.DikinLine.inner](lean/Main.lean#L442) (line 442) |
| The numbers p, b, δ (Section 4, Step 1) | [OAMD.DikinLine.pb_alg](lean/Main.lean#L500) (line 500), [OAMD.DikinLine.pb_facts](lean/Main.lean#L588) (line 588) |
| The line lemma (Section 4, Step 2) | [OAMD.DikinLine.line_lemma](lean/Main.lean#L41) (line 41), [OAMD.DikinLine.line_feasible](lean/Main.lean#L609) (line 609) |
| Optimality conditions of the trust-region step (Section 4, Step 3) | [OAMD.DikinLine.trs](lean/Main.lean#L114) (line 114) |
| Section 4, Step 4 | [OAMD.DikinLine.scalar_lower](lean/Main.lean#L650) (line 650) |
| **Theorem 1**: every α with 0 ≤ α ≤ φ_m(w) on [0,1] is a valid guarantee, for every m ≥ 2 | [OAMD.DikinLine.guarantee_of_le](lean/Main.lean#L738) (line 738) |
| The planar instance, its centre and norm (Section 5) | [OAMD.DikinLine.exS](lean/Main.lean#L858) (line 858), [OAMD.DikinLine.exq](lean/Main.lean#L873) (line 873), [OAMD.DikinLine.ex_center](lean/Main.lean#L899) (line 899), [OAMD.DikinLine.ex_hess](lean/Main.lean#L914) (line 914) |
| No valid guarantee exceeds φ_m(w) when the instance exists for w (Section 5, Steps 2 to 5) | [OAMD.DikinLine.le_of_guarantee](lean/Main.lean#L930) (line 930) |
| The rational certificates for m = 2 to 15 (Section 5, Step 1) | [OAMD.DikinLine.table](lean/Main.lean#L1098) (line 1098), [OAMD.DikinLine.good_all](lean/Main.lean#L1265) (line 1265) |
| φ_m has a minimum on [0,1] | [OAMD.DikinLine.exists_min](lean/Main.lean#L1298) (line 1298) |
| **Theorem 2**: for 2 ≤ m ≤ 15 the minimum of φ_m is the greatest valid guarantee | [OAMD.DikinLine.sharp_guarantee](lean/Main.lean#L1309) (line 1309) |
| For m = 2, 0.30099 is a valid guarantee and 0.301 is not | [OAMD.DikinLine.two_constraints](lean/Main.lean#L1320) (line 1320) |
| Theorems 1 and 2 with matrices, without the definitions above | [OAMD.DikinLineAudit.audit_all](lean/Audit.lean#L126) (line 126) |
| The statement for m = 2 with matrices | [OAMD.DikinLineAudit.audit_two](lean/Audit.lean#L136) (line 136) |

## How to read the formal statements

- In `Main.lean` the matrices Q_i and A are symmetric bilinear forms on ℝⁿ, and c_i and b are linear maps. `Audit.lean` states the same with
  matrices and vectors, and proves that the two versions are equivalent (`spec_iff`). It defines the norm yᵀHy as the second derivative of the barrier along a line.
- m counts the constraints and is stored in the type `Fin m`. The dimension n is quantified inside `Guarantee`, so one constant has to work for all n.
- A run includes the hypotheses that the feasible set is bounded and that the centre is strictly feasible and minimises the barrier. The minimisers are
  arbitrary, so ties are covered. If the trust-region solution is the centre, the line is a point and the output is the centre.
- The guarantee is stated for a minimum point and a maximum point of q on the feasible set. They exist because that set is compact. This existence is
  not proved in Lean and is not needed there.
- `sharp_guarantee` and `audit_all` say "greatest element of the set of valid guarantees" (`IsGreatest`). That the instance attains the value follows from the proof of
  `le_of_guarantee`. It is not a separate Lean statement.
- The statements are not empty. `audit_two` shows for m = 2 that some constants are valid and others are not.

## What Lean does not check

- Theorem 3, that is everything about the limit of m²α(m) and the second family of instances (Section 6).
- That the condition in Section 5, Step 1 fails at m = 16 and 17, and the 0.13 percent in Section 6. These are floating-point computations in `tests/check.py`.
- The remark that, for 2 ≤ m ≤ 15, the value is the same in every fixed dimension n ≥ 2, that the limit in Theorem 3 also
  holds in every fixed dimension n ≥ 2, and that the method is exact for n = 1.
- The second, shorter proof of the line lemma in Section 4, Step 2, and the numbers W in Section 5, Step 1. Lean has the first
  proof and slightly different numbers. `tests/check.py` checks the numbers W in exact arithmetic.
- The uniqueness of the trust-region solution in Section 5.
- The worked example. The program `tests/check.py` checks it in exact arithmetic.
- The rounded values in Section 2, and the agreement with Wang's constant. The program computes them.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
