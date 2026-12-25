# What Lean checks

Each row gives a claim of the paper and the Lean declarations that state or prove it. The audit file states the main
theorems again, without the definitions of the proof file.

| Claim in the paper | Proof file | Audit file |
|---|---|---|
| The class of functions (Section 1) | [OAMD.LineSearch.InClass](lean/Main.lean#L432) (line 432) | [Audit.Smooth](lean/Audit.lean#L19) (line 19) |
| Exact step and sharp step (Section 1) | [OAMD.LineSearch.ExactStep](lean/Main.lean#L645) (line 645), [OAMD.LineSearch.SharpStep](lean/Main.lean#L649) (line 649) | [Audit.Sharp](lean/Audit.lean#L27) (line 27) |
| The known guarantee (Section 1) | [OAMD.LineSearch.bound](lean/Main.lean#L706) (line 706) | [Audit.known_bound](lean/Audit.lean#L41) (line 41) |
| Theorem A, the equivalence | [OAMD.LineSearch.characterisation](lean/Main.lean#L921) (line 921) | [Audit.A](lean/Audit.lean#L48) (line 48) |
| Theorem A, uniqueness of p and r and the formula for the next point | [OAMD.LineSearch.axesUnique](lean/Main.lean#L1196) (line 1196) | [Audit.A_unique](lean/Audit.lean#L58) (line 58) |
| Theorem A, p and r written out, p not zero, values and gradient on the rectangle | [OAMD.LineSearch.forced](lean/Main.lean#L721) (line 721) | [Audit.A_explicit](lean/Audit.lean#L70) (line 70) |
| Theorem B | [OAMD.LineSearch.forcedSet](lean/Main.lean#L1171) (line 1171) | [Audit.B](lean/Audit.lean#L82) (line 82) |
| Theorem C, the three formulas | [OAMD.LineSearch.forever](lean/Main.lean#L779) (line 779) | [Audit.C](lean/Audit.lean#L93) (line 93) |
| Theorem C, N steps, for a starting point with nonzero gradient | [OAMD.LineSearch.manySteps](lean/Main.lean#L1235) (line 1235) | [Audit.C_many](lean/Audit.lean#L102) (line 102) |
| Existence of sharp steps | [OAMD.LineSearch.attained](lean/Main.lean#L1189) (line 1189) | [Audit.nonvacuous](lean/Audit.lean#L111) (line 111) |
| No sharp step in dimension one | [OAMD.LineSearch.notOnLine](lean/Main.lean#L1222) (line 1222) | [Audit.not_on_a_line](lean/Audit.lean#L117) (line 117) |
| Estimate (1) and its converse, that (1) gives membership in the class | [OAMD.LineSearch.between](lean/Main.lean#L509) (line 509), [OAMD.LineSearch.ofBetween](lean/Main.lean#L539) (line 539) |  |
| Step 1, estimate (2) and the map T | [OAMD.LineSearch.interp](lean/Main.lean#L42) (line 42), [OAMD.LineSearch.lip](lean/Main.lean#L144) (line 144) |  |
| Step 2, estimate (4) and equations (5) | [OAMD.LineSearch.residual](lean/Main.lean#L59) (line 59), [OAMD.LineSearch.tight](lean/Main.lean#L84) (line 84) |  |
| Step 3, the two directions | [OAMD.LineSearch.axes_geometry](lean/Main.lean#L294) (line 294) |  |
| Step 4, the two segments | [OAMD.LineSearch.scaled](lean/Main.lean#L190) (line 190) |  |
| Step 5, the rectangle | [OAMD.LineSearch.rectangle](lean/Main.lean#L337) (line 337), [OAMD.LineSearch.sharpForces](lean/Main.lean#L392) (line 392) |  |
| Steps 6 and 7, the converse | [OAMD.LineSearch.tightLower](lean/Main.lean#L803) (line 803), [OAMD.LineSearch.tightUpper](lean/Main.lean#L818) (line 818), [OAMD.LineSearch.gradOnRectangle](lean/Main.lean#L834) (line 834), [OAMD.LineSearch.sufficient](lean/Main.lean#L856) (line 856) |  |
| Step 8, the family of functions | [OAMD.LineSearch.model](lean/Main.lean#L980) (line 980), [OAMD.LineSearch.model_sharp](lean/Main.lean#L1056) (line 1056) |  |
| Step 9, two different values | [OAMD.LineSearch.flexible](lean/Main.lean#L1095) (line 1095) |  |
| Step 10, the next step | [OAMD.LineSearch.propagate](lean/Main.lean#L210) (line 210), [OAMD.LineSearch.orbit](lean/Main.lean#L237) (line 237) |  |

## How to read the formal statements

- The space `E` is any real inner product space. It need not be complete or finite-dimensional. In a space that is not complete a
  differentiable function may have no gradient. The theorems are about functions that have one at every point.
- `Smooth f g μ L` says that `g x` is the gradient of `f` at `x` for every `x`, that `f - μ/2‖·‖²` is convex, and that `g` is
  `L`-Lipschitz. The condition `0 < μ < L` is a separate hypothesis of each theorem.
- In an exact step the next point is `x₀ - a • g x₀` for some real `a`, and its value is at most the value at `x₀ - t • g x₀` for
  every `t ≥ 0`. A search over the whole line satisfies this too, so both conventions are covered.
- `Sharp` contains the condition `g x₀ ≠ 0`. The statement about `N` steps has the same condition as a hypothesis. Its right side is
  equality in the one-step bound. Under this hypothesis that is the same as "the first step is sharp", which is how the paper says it.
  In the paper's wording the condition is needed: at the minimiser the `N`-step equation reads 0 = 0, but no step from there is called sharp.
- In `C` and `C_many` the whole sequence of exact steps is given. The theorems do not construct it.
- p not zero is part of `forced`. That r is not zero follows from `μ‖p‖ = L‖r‖`.

## What Lean does not check

- That a minimiser and exact steps exist in the space of n real coordinates. They are hypotheses.
- The description of the rectangle in Section 3, in particular its side lengths and the position of the points.
- The numbers in Section 4 and the claim that the function h there belongs to the class. The program `tests/check.py` checks the numbers in
  exact arithmetic. The function h is the case `A(s) = max(s-1,0)²/2` of the family in Step 8, which Lean treats in general.
- The equivalence of equations (5) with the vanishing slack vectors of de Klerk, Glineur and Taylor.
- Novelty, credit and the text itself.
