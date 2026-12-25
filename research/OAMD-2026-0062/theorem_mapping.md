# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| General linear method, row sums one (Section 1) | [OAMD.SSPGLMAudit.GLM](lean/Audit.lean#L14) (line 14) |
| SSP at r, with N = 1 + rA (Section 1) | [OAMD.SSPGLMAudit.GLM.Admissible](lean/Audit.lean#L27) (line 27) |
| Stage times c = UT + A1 and the two order equations (Section 4) | [OAMD.SSPGLMAudit.GLM.stageTime](lean/Audit.lean#L35) (line 35), [OAMD.SSPGLMAudit.GLM.OrderTwo](lean/Audit.lean#L41) (line 41) |
| **Theorem 1**, bound: order two and SSP at r > 0 give r ≤ 2s | [OAMD.SSPGLMAudit.ssp_le_two_mul_stages](lean/Audit.lean#L47) (line 47); proof in [OAMD.SSPGLM.glm_ssp_bound](lean/Main.lean#L225) (line 225) |
| **Theorem 1**, the bound is attained for every s ≥ 1 | [OAMD.SSPGLMAudit.attained](lean/Audit.lean#L65) (line 65); proof in [OAMD.SSPGLM.midpoint_sharp](lean/Main.lean#L426) (line 426) |
| The Runge–Kutta case k = 1 (known) | [OAMD.SSPGLM.rk_ssp_bound](lean/Main.lean#L343) (line 343) |
| The two-step method of Section 3 meets the order equations and is SSP at r = 1 | [OAMD.SSPGLMAudit.twoStep](lean/Audit.lean#L93) (line 93), [OAMD.SSPGLMAudit.twoStep_ok](lean/Audit.lean#L102) (line 102) |
| Passage to averages and units (Section 4, equations (1) to (3)) | inside [OAMD.SSPGLM.glm_ssp_bound](lean/Main.lean#L225) (line 225) |
| H ≤ s from equations (1) to (3) (Section 5, Steps 2 and 4) | [OAMD.SSPGLM.core](lean/Main.lean#L145) (line 145) |
| Step 1, the test function G | [OAMD.SSPGLM.exists_potential](lean/Main.lean#L27) (line 27) |
| Step 1, inequality (4) | [OAMD.SSPGLM.jump](lean/Main.lean#L106) (line 106) |
| Step 3, the minimum principle | [OAMD.SSPGLM.nonneg_of_super](lean/Main.lean#L115) (line 115) |
| The matrix N of the midpoint method and its inverse | [OAMD.SSPGLM.midA](lean/Main.lean#L378) (line 378), [OAMD.SSPGLM.midM](lean/Main.lean#L382) (line 382), [OAMD.SSPGLM.mid_entry](lean/Main.lean#L385) (line 385), [OAMD.SSPGLM.mid_mul](lean/Main.lean#L394) (line 394) |

## How to read the formal statements

- `Audit.lean` defines the method by the matrices A, U, B, V and says "SSP at r" and "order two" from scratch. Its statements use no definition of `Main.lean`, except that
  the proof of `attained` takes the midpoint coefficients from there.
- `GLM.OrderTwo` is the existence of real vectors T and σ that solve the two order equations. So every starting procedure of the form in Section 1 is allowed.
- `ssp_le_two_mul_stages` holds for every k ≥ 1 and every s, also s = 0. For s = 0 it says that no such method exists.
- The bound is stated for each r > 0 at which the method is SSP. The statement for the supremum C follows at once and is not a separate Lean statement.
- The hypotheses can be met: `attained` gives a method for every s ≥ 1, and `twoStep_ok` gives one that uses two old solution values.
- Lean builds G by induction over the finite set of stage times. The paper uses the length of a set of intervals. The properties used are the same.
- `rk_ssp_bound` has the hypotheses in the form used for Runge–Kutta methods. It is a special case of `glm_ssp_bound`.

## What Lean does not check

- That order at least two, as defined with smooth F and a starting procedure in Section 1, implies the two order equations. Section 4 gives a written proof.
- The two arguments in Section 8 that derive Theorem 1 from the theorem of Aldous and Shepp and from the Runge–Kutta theorem. The program checks one composite method in exact arithmetic.
- The two examples in Section 2 that show why the conventions matter, and the convention that every new evaluation of F counts as a stage. In Lean s is the size of A.
- That the four matrices of Section 1 write a step as averages of old values and Euler steps, and that this keeps a size of the solution from growing. Lean takes the signs of these matrices as the definition of SSP at r.
- Corollary 2 on multistep Runge–Kutta methods, and the translation of such methods into the matrices A, U, B, V.
- The remark on zero-stability in Section 5, and the statements in Section 9, among them the one on order three.
- That r = 1 is the largest possible value for the two-step method, and that this method has order three. The program `tests/check.py` checks order three on monomials, and SSP at r = 1/2, 1 and 1.01.
- That the formal definitions match those of the literature. AI systems compared them. No human has.
- Novelty, credit and the text itself.
