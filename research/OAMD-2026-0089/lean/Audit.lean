import Main

/-! The statements below are written out from scratch. They use no definition of this study:
`Nat.digits b x` is the list of base-`b` digits of `x` (least significant first), its `sum` is the
digit sum, and `Nat.iterate f m` applies `f` exactly `m` times. -/

/-- Main theorem, for every number of iterations `m ≥ 1` and every base `b ≥ 2`. -/
example (b m a c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (ha : 0 < a) (hc : 0 < c) :
    (∀ n : ℕ, 0 < n →
      Nat.iterate (fun x => (Nat.digits b x).sum) m (a * n) =
        Nat.iterate (fun x => (Nat.digits b x).sum) m (c * n)) ↔
      ∃ i j : ℕ, a * b ^ i = c * b ^ j :=
  OAMD.DigitMul.iterate_digitSum_mul_eq_iff b m a c hb hm ha hc

/-- The case `m = 1`. -/
example (b a c : ℕ) (hb : 2 ≤ b) (ha : 0 < a) (hc : 0 < c) :
    (∀ n : ℕ, 0 < n → (Nat.digits b (a * n)).sum = (Nat.digits b (c * n)).sum) ↔
      ∃ i j : ℕ, a * b ^ i = c * b ^ j :=
  OAMD.DigitMul.digitSum_mul_eq_iff b a c hb ha hc

/-- The question as printed, "must `a = c`?", has the answer no, for every `m ≥ 1` and base `b ≥ 2`. -/
example (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ¬ ∀ a c : ℕ, 0 < a → 0 < c →
      (∀ n : ℕ, 0 < n →
        Nat.iterate (fun x => (Nat.digits b x).sum) m (a * n) =
          Nat.iterate (fun x => (Nat.digits b x).sum) m (c * n)) → a = c :=
  OAMD.DigitMul.question_as_printed_false b m hb hm

/-- Sanity check of the right-hand side: it is not always true (2 and 3 in base 10). -/
example : ¬ ∃ i j : ℕ, 2 * 10 ^ i = 3 * 10 ^ j := by
  rintro ⟨i, j, h⟩
  have h3 := congrArg (· % 3) h
  simp [Nat.mul_mod, Nat.pow_mod] at h3

/-- Hence, by the theorem, some `n` separates the digit sums of `2 n` and `3 n` in base 10
for every number of iterations `m ≥ 1`. -/
example (m : ℕ) (hm : 1 ≤ m) : ∃ n : ℕ, 0 < n ∧
    Nat.iterate (fun x => (Nat.digits 10 x).sum) m (2 * n) ≠
      Nat.iterate (fun x => (Nat.digits 10 x).sum) m (3 * n) := by
  by_contra h
  push Not at h
  have := (OAMD.DigitMul.iterate_digitSum_mul_eq_iff 10 m 2 3 (by norm_num) hm (by norm_num)
    (by norm_num)).mp h
  obtain ⟨i, j, hij⟩ := this
  have h3 := congrArg (· % 3) hij
  simp [Nat.mul_mod, Nat.pow_mod] at h3

/-- Among numbers not divisible by `b`, the printed question has the answer yes. -/
example (b m a c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (ha : 0 < a) (hc : 0 < c)
    (hba : ¬ b ∣ a) (hbc : ¬ b ∣ c) :
    (∀ n : ℕ, 0 < n →
      Nat.iterate (fun x => (Nat.digits b x).sum) m (a * n) =
        Nat.iterate (fun x => (Nat.digits b x).sum) m (c * n)) ↔ a = c :=
  OAMD.DigitMul.iterate_digitSum_mul_eq_iff_of_not_dvd b m a c hb hm ha hc hba hbc

#print axioms OAMD.DigitMul.iterate_digitSum_mul_eq_iff
#print axioms OAMD.DigitMul.iterate_digitSum_mul_eq_iff_of_not_dvd
#print axioms OAMD.DigitMul.question_as_printed_false
