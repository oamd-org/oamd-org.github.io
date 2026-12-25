# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Symmetric, nondecreasing, repetition-invariant mean on I (Sections 1 and 2) | [OAMD.WeakHardy.RegularMean](lean/Main.lean#L36) (line 36) |
| Weak Hardy mean (Section 1) | [OAMD.WeakHardy.IsWeakHardyOn](lean/Main.lean#L47) (line 47) |
| Hardy mean (Section 1) | [OAMD.WeakHardy.IsHardyOn](lean/Main.lean#L51) (line 51) |
| Quasi-arithmetic mean (Section 1), with its defining property | [OAMD.WeakHardy.qam](lean/Main.lean#L427) (line 427), [OAMD.WeakHardy.qam_spec](lean/Main.lean#L430) (line 430) |
| Quasi-arithmetic means are symmetric, nondecreasing and repetition invariant, for increasing f (Section 2) | [OAMD.WeakHardy.regularMean_qam](lean/Main.lean#L442) (line 442) |
| f and −f generate the same mean (Section 5) | [OAMD.WeakHardy.qam_neg](lean/Main.lean#L531) (line 531) |
| Step 1, comparison | [OAMD.WeakHardy.dilate](lean/Main.lean#L71) (line 71) |
| Step 2, repeating every term p times | [OAMD.WeakHardy.repeat_sum](lean/Main.lean#L78) (line 78) |
| Step 3, second inequality, in the form of a sum over the block from L to L + RL − 1 | [OAMD.WeakHardy.thin_sum](lean/Main.lean#L91) (line 91) |
| Steps 2 and 3 combined, multiplied by L | [OAMD.WeakHardy.rescale](lean/Main.lean#L120) (line 120) |
| Step 4, sorting | [OAMD.WeakHardy.exists_sort](lean/Main.lean#L174) (line 174), [OAMD.WeakHardy.sort_dominates](lean/Main.lean#L191) (line 191), [OAMD.WeakHardy.rearrange](lean/Main.lean#L222) (line 222) |
| Step 5, bad sequences with a small sum | [OAMD.WeakHardy.exists_bad](lean/Main.lean#L286) (line 286) |
| **Theorem 1** (Step 6) | [OAMD.WeakHardy.exists_isHardyOn](lean/Main.lean#L348) (line 348) |
| Corollary 2 for intervals of positive numbers | [OAMD.WeakHardy.quasiArithmetic_isWeakHardyOn_iff](lean/Main.lean#L544) (line 544) |
| The known direction (Theorem 3.1 of the source), for increasing f and positive intervals | [OAMD.WeakHardy.isWeakHardyOn_of_isHardyOn](lean/Main.lean#L479) (line 479) |
| **Corollary 2**, the conjecture, with 0 ∈ I allowed | [OAMD.WeakHardy.conjecture](lean/Main.lean#L576) (line 576) |
| **Corollary 3**, homogeneous means | [OAMD.WeakHardy.isHardyOn_iff_of_homogeneous](lean/Main.lean#L395) (line 395) |

## How to read the formal statements

- A sequence is a function from the natural numbers to the real numbers, with indices from 0. `M a n` is the mean of the
  first n terms. Nothing is assumed about `M a 0`, and the sums run over `M a (n + 1)`.
- `I.OrdConnected` says that I is an interval. In `conjecture`, the hypotheses say that all numbers in I are at least 0 and
  that I contains arbitrarily small positive numbers. This is "an interval with infimum 0 that contains positive numbers".
- `Summable` is convergence of a series. For terms that are at least 0 it means that the sum is finite.
- `IsHardyOn J M` asks for one real constant C such that, for every sequence in J with a finite sum, the sum of the means is finite
  and at most C times the sum of the sequence. In `conjecture` the set J is the open interval from 0 to ε, with ε in I and ε > 0.
- `RegularMean` has four conditions: the value lies between any two bounds from I of the arguments, and the mean is nondecreasing, symmetric and
  repetition invariant. The repetition is written with the sequence `a (i / m)`, where `/` rounds down.
- `qam` uses the inverse function of f on I that Mathlib provides. `qam_spec` shows that it has the right property.
- `lean/Audit.lean` states the results again without the definitions of this study: `audit_conjecture`, `audit_general` and
  `audit_homogeneous`. There the quasi-arithmetic mean is any function A with values in I for which f(A) is the average of the values of f.
  `audit_exists` shows that there is one. `audit_arithmetic` shows that the arithmetic mean on the positive numbers is not
  a weak Hardy mean, so the weak Hardy property is not automatic.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them. No human has.
- The direct argument at the end of Section 6, the two examples in Section 3, Carleman's inequality, the remark that uses Mulholland's theorem in Section 8, the two examples of means in Section 9, and the remark there that every ε in I works. The program
  `tests/check.py` recomputes the numbers of Section 3 and tests Steps 2 to 4 on 600 random lists.
- That a Hardy mean exists. This is classical, for example Carleman's inequality for the geometric mean.
- The statements about what was known, the credit, novelty, and the text itself.
