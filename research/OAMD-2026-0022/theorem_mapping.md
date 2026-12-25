# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Fair family (Section 1) | [OAMD.SlowFair.IsFair](lean/Main.lean#L33) (line 33) |
| P(T > t) as a proportion of sequences of t blocks, and E[T] as the sum of these over t ≥ 0 | [OAMD.SlowFair.tail](lean/Main.lean#L39) (line 39), [OAMD.SlowFair.expTime](lean/Main.lean#L44) (line 44) |
| The complements of the blocks form a Steiner system S(2, k, n): condition (4) of Theorem 1 | [OAMD.SlowFair.CoSteiner](lean/Main.lean#L47) (line 47) |
| The bound for P(T > t), the number θ and the bound M(n, ℓ) (Section 2) | [OAMD.SlowFair.bnd](lean/Main.lean#L51) (line 51), [OAMD.SlowFair.theta](lean/Main.lean#L199) (line 199), [OAMD.SlowFair.maxTime](lean/Main.lean#L415) (line 415) |
| Step 1, the mean number of missing points | [OAMD.SlowFair.sum_unseen](lean/Main.lean#L71) (line 71), [OAMD.SlowFair.miss_eq](lean/Main.lean#L151) (line 151) |
| Step 2, the inequality for numbers | [OAMD.SlowFair.defect](lean/Main.lean#L100) (line 100), [OAMD.SlowFair.defect_eq](lean/Main.lean#L103) (line 103), [OAMD.SlowFair.defect_nonneg](lean/Main.lean#L106) (line 106) |
| Step 3, pairs and convexity | [OAMD.SlowFair.sum_pairs](lean/Main.lean#L87) (line 87), [OAMD.SlowFair.sum_miss2](lean/Main.lean#L137) (line 137), [OAMD.SlowFair.jensen](lean/Main.lean#L233) (line 233) |
| Theorem 1, the bound for every t ≥ 1 | [OAMD.SlowFair.tail_le](lean/Main.lean#L275) (line 275) |
| Theorem 1, the bound for E[T] | [OAMD.SlowFair.expTime_le](lean/Main.lean#L444) (line 444) |
| Theorem 1, (2) implies (4) | [OAMD.SlowFair.coSteiner_of_eq_two](lean/Main.lean#L289) (line 289) |
| Theorem 1, (4) implies (3) | [OAMD.SlowFair.tail_eq_of_coSteiner](lean/Main.lean#L359) (line 359) |
| Theorem 1, (1) is equivalent to (4), for k ≥ 2 | [OAMD.SlowFair.expTime_eq_iff](lean/Main.lean#L453) (line 453) |
| Corollary 2, for a fair family whose complements form a Steiner system | [OAMD.SlowFair.slowest](lean/Main.lean#L476) (line 476) |
| The full model and its fairness | [OAMD.SlowFair.full](lean/Main.lean#L490) (line 490), [OAMD.SlowFair.full_isFair](lean/Main.lean#L493) (line 493) |
| Corollary 3(a), the full model is a slowest fair family for k = 2 | [OAMD.SlowFair.full_slowest_two](lean/Main.lean#L527) (line 527) |
| Corollary 3(b), the full model is strictly faster for k ≥ 3 | [OAMD.SlowFair.full_lt_steiner](lean/Main.lean#L539) (line 539) |
| Corollary 4, the formula for M(n, ℓ) with ℓ = q² and k = q + 1 | [OAMD.SlowFair.maxTime_projective](lean/Main.lean#L706) (line 706) |
| Worked example: the seven boxes, their fairness, the Steiner property, E[T] = 47/12, and the full model is strictly faster | [OAMD.SlowFair.fanoCompl](lean/Main.lean#L674) (line 674), [OAMD.SlowFair.fanoCompl_isFair](lean/Main.lean#L678) (line 678), [OAMD.SlowFair.fanoCompl_coSteiner](lean/Main.lean#L684) (line 684), [OAMD.SlowFair.fano_value](lean/Main.lean#L694) (line 694), [OAMD.SlowFair.full_lt_fano](lean/Main.lean#L700) (line 700) |
| For independent uniform draws on a probability space, the Lebesgue integral of the first covering time equals the sum used for E[T] | [OAMD.SlowFair.coverTime](lean/Main.lean#L563) (line 563), [OAMD.SlowFair.lintegral_coverTime](lean/Main.lean#L655) (line 655) |

## The audit file

`lean/Audit.lean` restates the main results without the definitions of this study and derives them from the declarations above.

| Statement | Audit declaration |
|---|---|
| Bound for the expected first covering time as a Lebesgue integral, with its equality case, for n − ℓ ≥ 2 | [audit_expectation](lean/Audit.lean#L11) (line 11) |
| Bound for the proportion of sequences of t blocks that do not cover, for t ≥ 1 and n − ℓ ≥ 1 | [audit_tail](lean/Audit.lean#L47) (line 47) |
| Strict comparison with the family of all ℓ-subsets, for n − ℓ ≥ 3 | [audit_full](lean/Audit.lean#L70) (line 70) |
| No fair family is slower than all ℓ-subsets, for n − ℓ = 2 | [audit_two](lean/Audit.lean#L86) (line 86) |
| The worked example with the seven boxes written out | [audit_fano](lean/Audit.lean#L99) (line 99) |

## How to read the formal statements

- Points are the elements of a finite type with ℓ + k elements, and k is a separate natural number. In the audit file the
  points are the numbers 0 to n−1 and k is written as n − ℓ.
- Every main statement assumes ℓ ≥ 1 and k ≥ 1, so the case ℓ = n is left out. The equality cases assume k ≥ 2.
- A family is a finite set of finite sets, so its blocks are different, as in the source. A fair family is nonempty, all its blocks have
  ℓ elements, and all points lie in the same number of blocks. For ℓ ≥ 1 it therefore covers all points, which the source also requires.
- The infinite sum for E[T] would be 0 by convention if it did not converge. The file proves that it converges
  ([OAMD.SlowFair.summable_tail](lean/Main.lean#L433), line 433).
- In `lintegral_coverTime` and `audit_expectation` the independent uniform draws are a hypothesis: any given sequence of t blocks from
  the family occurs with probability 1/bᵗ, where b is the number of blocks.
- `slowest` assumes that the Steiner complement is a fair family. The paper shows that this is automatic.

## What Lean does not check

- That the formal definitions match the wording of the source. AI systems compared them by reading both. No human has.
- The existence of Steiner systems other than the Fano plane, and Wilson's theorem.
- That the complements of a Steiner system always form a fair family (Section 5).
- Uniqueness in Corollary 3(a) as a separate statement. It follows from `slowest` and a short written argument.
- The remark on unequal probabilities at the end of Section 4.
- The limit 1/e in Corollary 4, the value 257/68 and the table in Section 5. The program `tests/check.py` computes the values exactly. The
  limit is a written proof.
- The existence of an infinite sequence of independent uniform draws. This is standard.
- The bounds on ℓ and on M(n, ℓ) in Section 8.
- Novelty, credit and the text itself.
