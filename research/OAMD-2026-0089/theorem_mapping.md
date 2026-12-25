# What Lean checks

Each row gives a claim of the paper and the Lean declaration that states or proves it.

| Claim in the paper | Lean declaration |
|---|---|
| Digit sum and block sums (Section 4.1) | [OAMD.DigitMul.S](lean/Main.lean#L16) (line 16), [OAMD.DigitMul.rep](lean/Main.lean#L19) (line 19) |
| Lemma A, blocks | [OAMD.DigitMul.S_add_mul_pow](lean/Main.lean#L33) (line 33), [OAMD.DigitMul.S_mul_rep](lean/Main.lean#L102) (line 102) |
| Lemma B | [OAMD.DigitMul.S_pow_mul](lean/Main.lean#L45) (line 45), [OAMD.DigitMul.S_pow](lean/Main.lean#L57) (line 57), [OAMD.DigitMul.S_pos](lean/Main.lean#L67) (line 67), [OAMD.DigitMul.S_eq_one](lean/Main.lean#L83) (line 83) |
| Lemma C | [OAMD.DigitMul.exists_exp](lean/Main.lean#L129) (line 129) |
| Lemma D | [OAMD.DigitMul.iter_step](lean/Main.lean#L420) (line 420) |
| The relation x ≈ y (Section 2) | [OAMD.DigitMul.Rel](lean/Main.lean#L267) (line 267) |
| Proposition E, Step 1, the comparison of exponents | [OAMD.DigitMul.ratio_lt](lean/Main.lean#L270) (line 270), [OAMD.DigitMul.ratio](lean/Main.lean#L294) (line 294) |
| Proposition E, Step 1 | [OAMD.DigitMul.strong_of_weak](lean/Main.lean#L316) (line 316) |
| Proposition E, Step 2, the multipliers n_r | [OAMD.DigitMul.key](lean/Main.lean#L159) (line 159) |
| Proposition E, Step 3 | [OAMD.DigitMul.cancel](lean/Main.lean#L242) (line 242) |
| Proposition E, Steps 2 to 4 together | [OAMD.DigitMul.main_of_strong](lean/Main.lean#L336) (line 336) |
| The decomposition a = a1 a2 (Step 2) | [OAMD.DigitMul.decomp](lean/Main.lean#L140) (line 140) |
| The induction on m (Section 4.2) | [OAMD.DigitMul.iter_main](lean/Main.lean#L435) (line 435) |
| Theorem 1 | [OAMD.DigitMul.iterate_digitSum_mul_eq_iff](lean/Main.lean#L453) (line 453) |
| Theorem 1 for m = 1 | [OAMD.DigitMul.digitSum_mul_eq_iff](lean/Main.lean#L468) (line 468) |
| Corollary 2 | [OAMD.DigitMul.iterate_digitSum_mul_eq_iff_of_not_dvd](lean/Main.lean#L484) (line 484) |
| The question as printed has the answer no (Section 1) | [OAMD.DigitMul.question_as_printed_false](lean/Main.lean#L475) (line 475) |

## How to read the formal statements

- The digit sum of `x` in base `b` is `(Nat.digits b x).sum`, where `Nat.digits` is Mathlib's list of
  base-`b` digits. The `m`-fold iterate is Mathlib's `Nat.iterate`, written `f^[m]`.
- "For all `n`" means all `n` with `0 < n`, as in the source, where `N` is the set of positive integers.
- `a ≈ c` is written `∃ i j, a * b ^ i = c * b ^ j`.
- `lean/Audit.lean` restates Theorem 1, the case `m = 1`, Corollary 2 and the failure of the printed
  question with Mathlib's definitions only, and derives them from the declarations above. It also proves that
  the right side of Theorem 1 fails for `a = 2`, `c = 3`, `b = 10`, and hence that some `n` separates the
  iterated digit sums of `2n` and `3n` for every `m ≥ 1`.

## What Lean does not check

- That the formal statements match the wording of the source. We compared them by reading both.
- The worked example of Section 3, the two values and the range `n ≤ 20000` for `a = 9`, `c = 18`, and a search for `m = 1`
  (bases 2, 3 and 10, `a < c ≤ 60`, `n ≤ 2000`). The program `tests/check.py` computes them.
- That 16111111111 is the least `n` with a difference for `a = 9`, `c = 18`, `m = 2`. This is a short written argument in Section 3.
- Novelty, credit and the text itself.
