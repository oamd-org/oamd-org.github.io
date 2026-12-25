# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The class F(μ,L): f differentiable, f − (μ/2)x² convex, f′ L-Lipschitz (Section 1) | [OAMD.HeavyBallFarStarts.InClass](lean/Main.lean#L641) (line 641) |
| Polyak's step size and momentum (Section 1) | [OAMD.HeavyBallFarStarts.step](lean/Main.lean#L661) (line 661), [OAMD.HeavyBallFarStarts.mom](lean/Main.lean#L663) (line 663) |
| The heavy-ball recursion (Section 1) | [OAMD.HeavyBallFarStarts.IsRun](lean/Main.lean#L666) (line 666) |
| **Theorem 1**, end point included | [OAMD.HeavyBallFarStarts.far_starts_fail](lean/Main.lean#L836) (line 836) |
| **Theorem 2**, with the unbounded runs | [OAMD.HeavyBallFarStarts.every_start](lean/Main.lean#L894) (line 894) |
| **Theorem 3** | [OAMD.HeavyBallFarStarts.runs_bounded](lean/Main.lean#L961) (line 961) |
| γL = (1+q)² and γμ = (1−q)² (Section 4, Step 1) | [OAMD.HeavyBallFarStarts.params](lean/Main.lean#L672) (line 672) |
| The threshold in terms of q (Section 4, Step 1, and Section 6) | [OAMD.HeavyBallFarStarts.threshold](lean/Main.lean#L690) (line 690), [OAMD.HeavyBallFarStarts.threshold_le](lean/Main.lean#L737) (line 737) |
| Every 2q-Lipschitz h belongs to a function of the class (Section 4, Step 1) | [OAMD.HeavyBallFarStarts.realize](lean/Main.lean#L766) (line 766) |
| The function h with three kinks and its slopes (Section 4, Step 2) | [OAMD.HeavyBallFarStarts.h4](lean/Main.lean#L108) (line 108), [OAMD.HeavyBallFarStarts.sl_bound](lean/Main.lean#L111) (line 111), [OAMD.HeavyBallFarStarts.h4_lip](lean/Main.lean#L119) (line 119) |
| Trapped pairs are kept, and prevent convergence (Section 4, Step 3) | [OAMD.HeavyBallFarStarts.Inv](lean/Main.lean#L155) (line 155), [OAMD.HeavyBallFarStarts.inv_step](lean/Main.lean#L164) (line 164), [OAMD.HeavyBallFarStarts.inv_no_limit](lean/Main.lean#L193) (line 193) |
| Starts on the right and on the left (Section 4, Steps 4 and 5) | [OAMD.HeavyBallFarStarts.start_right](lean/Main.lean#L217) (line 217), [OAMD.HeavyBallFarStarts.start_left](lean/Main.lean#L228) (line 228) |
| The minimiser of h exists (used in Section 4, Step 6) | [OAMD.HeavyBallFarStarts.fixed_point](lean/Main.lean#L580) (line 580) |
| The function of two slopes and its four steps (Section 5, Step 2) | [OAMD.HeavyBallFarStarts.two](lean/Main.lean#L294) (line 294), [OAMD.HeavyBallFarStarts.two_step](lean/Main.lean#L322) (line 322), [OAMD.HeavyBallFarStarts.two_run](lean/Main.lean#L345) (line 345) |
| The starts in Theorem 2 (Section 5, Step 3) | [OAMD.HeavyBallFarStarts.two_start](lean/Main.lean#L366) (line 366), [OAMD.HeavyBallFarStarts.two_fails](lean/Main.lean#L385) (line 385) |
| Inequality (2) (Section 6, Step 1) | [OAMD.HeavyBallFarStarts.interp](lean/Main.lean#L441) (line 441) |
| The quadratic S and its lower bounds (Section 6, Steps 2 and 3) | [OAMD.HeavyBallFarStarts.Sq](lean/Main.lean#L452) (line 452), [OAMD.HeavyBallFarStarts.Sq_ge](lean/Main.lean#L458) (line 458), [OAMD.HeavyBallFarStarts.Sq_coer](lean/Main.lean#L489) (line 489) |
| Boundedness for the recursion with a function of bounded slope (Section 6) | [OAMD.HeavyBallFarStarts.bdd0](lean/Main.lean#L514) (line 514), [OAMD.HeavyBallFarStarts.bdd_core](lean/Main.lean#L602) (line 602) |
| Runs from rest exist for every function and every start | [OAMD.HeavyBallFarStarts.exists_run](lean/Main.lean#L829) (line 829) |
| The class is not empty for 0 < μ ≤ L (check of the definition) | [OAMD.HeavyBallFarStarts.quad_inClass](lean/Main.lean#L647) (line 647) |

## How to read the formal statements

- A run is a sequence `x 0, x 1, x 2, …` in which `x 0` plays the role of $x_{-1}$ and `x 1` the role of $x_0$. Starting at rest is the
  condition `x 1 = x 0`. So every index is one higher than in the paper.
- `far_starts_fail` assumes only 0 < μ, 9 + 4√5 ≤ L/μ and 0 < δ. The function is chosen before the start, and it may depend on δ.
- `every_start` takes the number u as a variable with 1 < u and u⁴ = (1+√17)/2. Its conclusion "unbounded" says that some term is larger than any given number.
- `runs_bounded` assumes 0 < μ < L and L/μ ≤ 9 + 4√5. The two starting values are arbitrary.
- `lean/Audit.lean` restates Theorem 1 (`audit_far_starts`, line 8), Theorem 2 (`audit_every_start`, line 22) and
  Theorem 3 (`audit_bounded`, line 59) in terms of Mathlib only, without the definitions of this study, and derives them from the
  declarations above. It also proves that u exists and that 73.00 < κ₂ < 73.01 (`audit_kappa`, line 37), and that runs from rest exist (`audit_run`, line 69).

## What Lean does not check

- That a point where f′ vanishes is the minimiser of f. This is standard for convex functions.
- That the formal class is the class F(μ,L) as described by slopes in Section 1. AI systems compared the two descriptions by reading both. No human has.
- That the function in Theorem 2 consists of two parabolas, and the formula for it. The Lean theorem says that some function has the stated property.
- The numbers of the worked example and of the example at the end of Section 5. The program `tests/check.py` recomputes them.
- The paragraph on what the failing runs do in Section 4, and the remark that Theorem 1 is the same as failure outside a bounded interval.
- That the theorems answer the questions of OAMD-2026-0021 as they were meant.
- Everything said about earlier work, credit and novelty.
