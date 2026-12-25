# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Bollobás (k,t)-tuple of size m (Section 1) | [OAMD.SetTuples.IsBollobasTuple](lean/Main.lean#L394) (line 394) |
| The sets A_{j,i}(φ), the blocks D_j, the reciprocal multinomial coefficient, the sum Σ (Section 1) | [OAMD.SetTuples.merged](lean/Main.lean#L398) (line 398), [OAMD.SetTuples.block](lean/Main.lean#L172) (line 172), [OAMD.SetTuples.invMultinomial](lean/Main.lean#L176) (line 176), [OAMD.SetTuples.weight](lean/Main.lean#L179) (line 179), [OAMD.SetTuples.tupleSum](lean/Main.lean#L404) (line 404) |
| **Theorem A**, first inequality in (2) | [OAMD.SetTuples.tupleSum_le](lean/Main.lean#L662) (line 662) |
| **Theorem A**, the bound 1/2 | [OAMD.SetTuples.tupleSum_le_half](lean/Main.lean#L690) (line 690) |
| Σ < 1/2 for t ≥ 3 and m ≥ 4 | [OAMD.SetTuples.tupleSum_lt_half](lean/Main.lean#L699) (line 699) |
| **Theorem B**, part: for t ≥ 3, Σ = 1/2 forces t = m = 3 | [OAMD.SetTuples.eq_half_only](lean/Main.lean#L708) (line 708) |
| **Theorem B**, part: the six permutations form a Bollobás (3,3)-tuple with Σ = 1/2 (Section 3) | [OAMD.SetTuples.perms_tuple](lean/Main.lean#L724) (line 724), [OAMD.SetTuples.perms_sum](lean/Main.lean#L726) (line 726) |
| Theorem A restated without the definitions of this study | [audit_bound](lean/Audit.lean#L10) (line 10) |
| m/((m−1)²+2) ≤ 1/2 for m ≥ 3 | [audit_half](lean/Audit.lean#L46) (line 46) |
| There is a Bollobás (3,3)-tuple on six points with Σ = 1/2, restated without the definitions of this study | [audit_example](lean/Audit.lean#L52) (line 52) |
| LYM inequality and Sperner's bound (start of Section 4) | [OAMD.SetTuples.lym](lean/Main.lean#L37) (line 37), [OAMD.SetTuples.sperner](lean/Main.lean#L118) (line 118) |
| Step 0, facts (i) and (ii) | [OAMD.SetTuples.not_mem_of_ne](lean/Main.lean#L422) (line 422), [OAMD.SetTuples.extend_inj](lean/Main.lean#L408) (line 408), [OAMD.SetTuples.full_disjoint](lean/Main.lean#L440) (line 440) |
| Step 1, the product of binomial coefficients and estimate (3) | [OAMD.SetTuples.invMultinomial_succ](lean/Main.lean#L200) (line 200), [OAMD.SetTuples.block_succ](lean/Main.lean#L187) (line 187), [OAMD.SetTuples.card_le_blocks](lean/Main.lean#L218) (line 218), [OAMD.SetTuples.weight_succ_le](lean/Main.lean#L233) (line 233) |
| Step 2, the antichains and the repeated use of LYM | [OAMD.SetTuples.chain_full](lean/Main.lean#L455) (line 455), [OAMD.SetTuples.iterated_lym](lean/Main.lean#L290) (line 290) |
| Step 3, the antichain in P and estimate (5) | [OAMD.SetTuples.separates_first](lean/Main.lean#L537) (line 537), [OAMD.SetTuples.central](lean/Main.lean#L139) (line 139), [OAMD.SetTuples.two_sided](lean/Main.lean#L156) (line 156) |
| Conclusion for k = t | [OAMD.SetTuples.tupleSum_bound](lean/Main.lean#L564) (line 564) |

## How to read the formal statements

- The number `t` is written `n + 2` with `1 ≤ n`, so `t ≥ 3`. The hypothesis `n + 2 ≤ m` is `m ≥ t`. The map `φ` is assumed to be surjective, as in the source. Then `k ≥ t` follows.
- Indices start at 0. The indices `0, …, t - 1` stand for `1, …, t` in the paper.
- The ground set is a finite type. The source works with finite sets, so this is no restriction.
- "At least `t` of the indices are distinct" is written as: the set of values of the sequence has at least `t` elements.
- A sequence `σ` is an injective map `s` on `t - 1` places. `Fin.snoc s (s 0)` adds `σ(1)` again as the last entry.
- A point is in the `j`-th block when it lies in the `j`-th set and in no earlier set `A_{h,σ(h)}(φ)`. The source subtracts the earlier blocks instead of the earlier sets. Both have the same union, so the blocks are the same.
- The reciprocal of the multinomial coefficient is written with factorials, as a rational number. The blocks are disjoint, so the sum of their sizes is the size of their union, as in the source.
- The two proofs about the six permutations are finite computations that the Lean kernel carries out (`decide +kernel`). They use no extra axiom.

## What Lean does not check

- **The rest of Theorem B**: that for t ≥ 3 the value Σ = 1/2 forces k = 3, and that the six permutations are the only example with t ≥ 3 and this value. This has a **written proof only** (Section 5).
- The values 13/30, 2/35035 and 1/1401400 in Section 3. The program `tests/check.py` computes them with exact fractions.
- The short argument at the end of Section 4 that equality fails. Its conclusion Σ < 1 also follows from Theorem A, which Lean checks.
- That (5) is strict for m ≥ 4, the maximum for k = t = m (both in Section 8), and that for t ≥ 3 the sum Σ tends to 0 when m grows. These follow from the written text in a few lines.
- That the formal definitions match the wording of the source. AI systems compared them with the source. No human has.
- Novelty, credit and the text itself.
