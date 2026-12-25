# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| The laws of $X+Y$ and $X-Y$, entropy, probability law (Section 1) | [OAMD.SumDiff.sumLaw](lean/Main.lean#L226) (line 226), [OAMD.SumDiff.diffLaw](lean/Main.lean#L230) (line 230), [OAMD.SumDiff.entropy](lean/Main.lean#L234) (line 234), [OAMD.SumDiff.IsLaw](lean/Main.lean#L237) (line 237) |
| "There are i.i.d. $X,Y$ with values in $G$ and $H(X+Y)>H(X-Y)$" | [OAMD.SumDiff.SumCanExceed](lean/Main.lean#L241) (line 241) |
| Theorem 1 | [OAMD.SumDiff.sumCanExceed_iff](lean/Main.lean#L677) (line 677) |
| Corollary 2 (Remark 3 of the source). In Lean `ZMod 0` is the group of integers, so the statement there reads "$m=0$ or $m\ge4$" | [OAMD.SumDiff.zmod_iff](lean/Main.lean#L689) (line 689) |
| Theorem 3, part 1: two values are not enough in any abelian group | [OAMD.SumDiff.two_points](lean/Main.lean#L728) (line 728), [OAMD.SumDiff.three_le_support](lean/Main.lean#L794) (line 794) |
| Theorem 3, part 1: three values in $\mathbb Z/4\mathbb Z$ (the die of Section 3) | [OAMD.SumDiff.z4_three](lean/Main.lean#L825) (line 825) |
| Theorem 3, part 2: at most five integers | [OAMD.SumDiff.int_five](lean/Main.lean#L710) (line 710) |
| Section 4, Step 1: entropy from whole-number weights | [OAMD.SumDiff.entropy_eval](lean/Main.lean#L269) (line 269), [OAMD.SumDiff.entropy_nat](lean/Main.lean#L307) (line 307) |
| Section 4, Steps 1 and 2: a whole-number inequality gives an example in every group that receives the values | [OAMD.SumDiff.witness](lean/Main.lean#L351) (line 351) |
| Section 4, Step 3: the lines of the table | [OAMD.SumDiff.of_int](lean/Main.lean#L414) (line 414), [OAMD.SumDiff.of_z4](lean/Main.lean#L419) (line 419), [OAMD.SumDiff.of_z5](lean/Main.lean#L423) (line 423), [OAMD.SumDiff.of_z6](lean/Main.lean#L427) (line 427), [OAMD.SumDiff.of_z7](lean/Main.lean#L431) (line 431), [OAMD.SumDiff.of_z8](lean/Main.lean#L435) (line 435), [OAMD.SumDiff.of_z9](lean/Main.lean#L439) (line 439), [OAMD.SumDiff.of_z10](lean/Main.lean#L443) (line 443), [OAMD.SumDiff.of_z33](lean/Main.lean#L448) (line 448) |
| Section 4, Step 4: an element of infinite order or of order at least 4 | [OAMD.SumDiff.exists_lift](lean/Main.lean#L556) (line 556), [OAMD.SumDiff.of_order](lean/Main.lean#L570) (line 570) |
| Section 4, Step 4: all orders at most 3 | [OAMD.SumDiff.of_small_orders](lean/Main.lean#L608) (line 608) |
| Section 5: every element is its own inverse | [OAMD.SumDiff.not_of_two](lean/Main.lean#L545) (line 545) |
| Section 5: the claim about $\psi$ | [OAMD.SumDiff.low](lean/Main.lean#L54) (line 54), [OAMD.SumDiff.high](lean/Main.lean#L62) (line 62), [OAMD.SumDiff.log_bound](lean/Main.lean#L69) (line 69), [OAMD.SumDiff.ratio_antitone](lean/Main.lean#L99) (line 99), [OAMD.SumDiff.key](lean/Main.lean#L136) (line 136), [OAMD.SumDiff.key'](lean/Main.lean#L153) (line 153) |
| Section 5: inequality (1) | [OAMD.SumDiff.three](lean/Main.lean#L168) (line 168), [OAMD.SumDiff.z3_real](lean/Main.lean#L188) (line 188) |
| Section 5: three elements (Theorem 1 of the source) | [OAMD.SumDiff.not_of_card_three](lean/Main.lean#L489) (line 489) |

## How to read the formal statements

- A distribution is a function `p : G →₀ ℝ`, that is, a real function on `G` that is zero except at finitely many points. `IsLaw p` says that all values are
  at least `0` and that they add up to `1`. Distributions with infinitely many values are not covered.
- `sumLaw p` adds the weight `p x * p y` at the point `x + y`, for all pairs `x, y`. This is the law of `X + Y` for independent `X`, `Y` with law `p`. `diffLaw p` does the same with `x - y`.
  Random variables on a probability space do not occur in the Lean file. The step from random variables to these laws is the usual definition of independence.
- `entropy` uses the natural logarithm. In Lean `log 0 = 0`, so the terms with weight `0` vanish, as in the text.
- In `sumCanExceed_iff` the condition on three elements is `Nat.card G ≠ 3`. For an infinite group `Nat.card G` is `0`, so the condition holds.
- `three_le_support` and `two_points` hold for all weights at least `0`, not only for total weight `1`.
- The whole-number inequalities are checked by `decide +kernel`, that is, by computation inside the Lean kernel. `native_decide` is not used.
- `lean/Audit.lean` states Theorem 1, Corollary 2 and Theorem 3, parts 1 and 2, again without the definitions of this study and derives them from the declarations above.

## What Lean does not check

- **Theorem 3, part 3: three values are not enough in the integers.** This is a written proof (Section 6, from "Part 3" on).
  The program `tests/three_values.py` checks its formula and its constants in floating-point arithmetic.
- The rewriting of inequality (1) with $c=0$ as inequality (2) in Section 6. Lean checks (1), not (2).
- The reduction of sets of four integers to three kinds in Section 7. This is a written argument.
- The numerical evidence for four integers in Section 7. It comes from the program `tests/four_values.cpp`, which uses floating-point arithmetic.
- The decimal numbers in Section 3 and the lists S and D in the table of Section 4 as they are printed. The program `tests/check.py` prints these lists. Lean computes them itself.
- That the formal statements match the wording of the source. An AI system compared them by reading both texts.
- The remark on distributions with infinitely many values in Section 7.
- Novelty, credit and the text itself.
