# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The class F(μ,L): f differentiable, f − (μ/2)x² convex, f′ L-Lipschitz (Section 1) | [OAMD.HeavyBallRest.InClass](lean/Main.lean#L482) (line 482) |
| Polyak's step size and momentum (Section 1) | [OAMD.HeavyBallRest.step](lean/Main.lean#L502) (line 502), [OAMD.HeavyBallRest.mom](lean/Main.lean#L504) (line 504) |
| The heavy-ball recursion (Section 1) | [OAMD.HeavyBallRest.IsRun](lean/Main.lean#L507) (line 507) |
| Theorem, part (a), end point included | [OAMD.HeavyBallRest.fails_from_rest](lean/Main.lean#L578) (line 578) |
| Theorem, part (b), in the form that every run converges to a zero of f′ (known result) | [OAMD.HeavyBallRest.converges](lean/Main.lean#L652) (line 652) |
| The equivalence for runs from rest | [OAMD.HeavyBallRest.rest_convergence_iff](lean/Main.lean#L691) (line 691) |
| γL = (1+q)² and γμ = (1−q)² (Section 4) | [OAMD.HeavyBallRest.params](lean/Main.lean#L513) (line 513) |
| κ < 9+4√5 if and only if q + q² < 1 (Section 4) | [OAMD.HeavyBallRest.threshold](lean/Main.lean#L531) (line 531) |
| The function h with four kinks (Section 5, Step 2) | [OAMD.HeavyBallRest.pl](lean/Main.lean#L72) (line 72), [OAMD.HeavyBallRest.hh](lean/Main.lean#L127) (line 127) |
| All slopes of h lie between −2q and 2q (Section 5, Step 3) | [OAMD.HeavyBallRest.hh_lip](lean/Main.lean#L136) (line 136) |
| The run and its recursion (Section 5, Steps 1 and 4) | [OAMD.HeavyBallRest.orb](lean/Main.lean#L104) (line 104), [OAMD.HeavyBallRest.orb_rec](lean/Main.lean#L165) (line 165) |
| The three limits (Section 5, Step 1) | [OAMD.HeavyBallRest.orb_tendsto](lean/Main.lean#L236) (line 236) |
| Inequality (3) (Section 6, Step 1) | [OAMD.HeavyBallRest.interp](lean/Main.lean#L287) (line 287) |
| The quadratic S and the lower bound (Section 6, Steps 2 and 3) | [OAMD.HeavyBallRest.Sq](lean/Main.lean#L298) (line 298), [OAMD.HeavyBallRest.Sq_ge](lean/Main.lean#L304) (line 304) |
| Convergence for the recursion with a function of bounded slope (Section 6, Steps 2 to 4) | [OAMD.HeavyBallRest.conv0](lean/Main.lean#L335) (line 335), [OAMD.HeavyBallRest.conv_core](lean/Main.lean#L438) (line 438) |
| The class is not empty for 0 < μ ≤ L (check of the definition) | [OAMD.HeavyBallRest.quad_inClass](lean/Main.lean#L488) (line 488) |

## How to read the formal statements

- A run is a sequence `x 0, x 1, x 2, …` in which `x 0` plays the role of $x_{-1}$ and `x 1` the role of $x_0$. Starting at rest is the
  condition `x 1 = x 0`. The limits of `x (3k+1)`, `x (3k+2)`, `x (3k+3)` in Lean are those of $x_{3k}$, $x_{3k+1}$, $x_{3k+2}$ in the paper.
- `fails_from_rest` assumes only 0 < μ and 9 + 4√5 ≤ L/μ. The three limits are stated to be different.
- `converges` and `rest_convergence_iff` assume 0 < μ < L. In `converges` the two starting values are arbitrary.
- `lean/Audit.lean` restates part (a) (`audit_fails`, line 8), part (b) (`audit_converges`, line 22) and the equivalence
  (`audit_iff`, line 32) in terms of Mathlib only, without the definitions of this study, and derives them from the declarations above.

## What Lean does not check

- That a point where f′ vanishes is the minimiser of f. This is standard for convex functions.
- That the formal class is the class F(μ,L) as described by slopes in Section 1, and that it is the class of the source. AI systems compared them by reading both. No human has.
- That the statement answers the question as its author meant it.
- The numbers of the worked example, and the leading minors quoted in Section 6, Step 3. The program `tests/check.py` recomputes the example and
  tests the quadratic form at random rational points. It does not compute the minors. Lean proves the lower bound with squares instead.
- The remarks on where the formula comes from and on the frequency form of the certificate.
- The short arguments in Sections 8 and 9: failure from rest from the known cycles, the eigenvalue 2q³ and the intervals of failing starts.
- Everything said about earlier work, credit and novelty.
