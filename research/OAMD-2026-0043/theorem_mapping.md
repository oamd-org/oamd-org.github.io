# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Theorem 1: for 1 ≤ b < min(k, d), some cyclic burst and some signal have error above 1/k | [OAMD.BurstGap.strict](lean/Main.lean#L961) (line 961), restated in [Audit.strict](lean/Audit.lean#L34) (line 34) |
| Theorem 2: explicit gap, under the same conditions | [OAMD.BurstGap.explicit_gap](lean/Main.lean#L889) (line 889), restated in [Audit.explicit_gap](lean/Audit.lean#L51) (line 51) |
| Theorem 3: the bound by the planar value, for d ≥ 2 and 2 ≤ r ≤ n/2 with rL ≡ ±1 modulo n | [OAMD.BurstGap.dimension_free](lean/Main.lean#L1032) (line 1032), restated in [Audit.planar_floor](lean/Audit.lean#L91) (line 91) |
| Theorem 3: the case n = kL+1 with d, k, L ≥ 2, and that the value is larger than 1/k | [OAMD.BurstGap.one_extra](lean/Main.lean#L1134) (line 1134), restated in [Audit.one_extra](lean/Audit.lean#L70) (line 70) |
| All squared lengths equal d/n (Section 2) | [OAMD.BurstGap.norm_count](lean/Main.lean#L725) (line 725) |
| The slack as a form and as a vector (Section 5). Lean uses E·I − W_i, without the factor n/d | [OAMD.BurstGap.slack](lean/Main.lean#L574) (line 574), [OAMD.BurstGap.slackVec](lean/Main.lean#L577) (line 577) |
| Trace of a slack (Section 5) | [OAMD.BurstGap.slack_trace](lean/Main.lean#L625) (line 625) |
| Tool (a), slide | [OAMD.BurstGap.slide_vec](lean/Main.lean#L643) (line 643), [OAMD.BurstGap.slide_form](lean/Main.lean#L658) (line 658) |
| Tool (b), packing | [OAMD.BurstGap.packing](lean/Main.lean#L709) (line 709) |
| Tool (c), contraction | [OAMD.BurstGap.slack_contract](lean/Main.lean#L635) (line 635), from [OAMD.BurstGap.slack_cs](lean/Main.lean#L606) (line 606) |
| Section 6, Step 1 | [OAMD.BurstGap.one_step](lean/Main.lean#L666) (line 666) |
| Section 6, Step 2 | [OAMD.BurstGap.chain](lean/Main.lean#L745) (line 745) |
| A vector orthogonal to b < d given ones (Section 6, Step 3) | [OAMD.BurstGap.exists_normal](lean/Main.lean#L734) (line 734) |
| Section 6, Step 3 | [OAMD.BurstGap.gap_of_cap](lean/Main.lean#L810) (line 810) |
| Section 6, Step 4 | [OAMD.BurstGap.explicit_gap](lean/Main.lean#L889) (line 889) |
| The size of the frequency factor (Section 7) | [OAMD.Burst.gain](lean/Main.lean#L282) (line 282) |
| The frequency factor is at least ρ, and ρ > 1/r (Section 7) | [OAMD.Burst.spectral](lean/Main.lean#L325) (line 325) |
| The Fourier estimate for a sequence with sum zero (Section 7) | [OAMD.Burst.energy](lean/Main.lean#L514) (line 514) |

## How to read the formal statements

- A frame is a function on the natural numbers with period n, so a burst may run past the end of the list and continue
  at its start. All vectors have the same length, and
  the Parseval condition is that the squares of the n readings of any signal x add up to the square of the length of x.
- Theorem 1 is stated with a burst start j < n and a signal x. A strict inequality forces x ≠ 0.
- Theorems 2 and 3 hold for every number E such that each burst error is at most E, that is, for every E with
  W_j ≤ E·I for all j. The worst burst error is the smallest such number.
- `lean/Audit.lean` restates the four theorems with vectors given by real coordinates and without any definition of
  `Main.lean`, and derives them from the declarations above. It also shows, with four vectors in the plane, that
  the hypotheses of Theorem 1 can be satisfied.

## What Lean does not check

- That the largest eigenvalue of a positive semidefinite matrix W is the smallest E with W ≤ E·I, and that the two
  forms of the Parseval condition are the same. Both are standard.
- The two examples at the end of Section 2 (b = k, and bursts that stay inside the list), the worked example, and Section 4.
- The last paragraph of Section 7, on common factors and on L = 1 and L = n−1.
- Theorem 4 and Theorem 5. They are written proofs. `tests/check.py` compares their formulas with
  direct computation for selected sizes, which is not a proof.
- The numerical statements in Section 12.
- That the planar value is optimal for d = 2. This is checked in the note OAMD-2026-0009.
- Credit, novelty and the text itself.
