import Main

/-!
# Audit

The main statements again, with Mathlib notions only. No definition of `Main` occurs in the
statements `audit_conjecture`, `audit_general` and `audit_homogeneous`.

A sequence `a₁, a₂, …` is a function `a : ℕ → ℝ` with indices from `0`, and `A a n` is the mean of
the first `n` terms. The quasi-arithmetic mean enters as any `A` with `A a n ∈ I` and
`f (A a n) = (f (a 0) + ⋯ + f (a (n-1))) / n` for `n ≥ 1`. As `f` is injective on `I`, this
determines `A a n`, and `audit_exists` shows that such an `A` exists.
-/

open Finset

/-- **The conjecture.** `I ⊆ [0,∞)` is an interval that contains arbitrarily small positive
numbers, `f` is continuous and strictly monotone on `I`, and `A a n` is the quasi-arithmetic mean of
`a 0, …, a (n-1)`. Left: the sum of the means is finite for every summable sequence in `I`.
Right: for some positive `ε ∈ I` one constant `C` works for all summable sequences in `(0,ε)`. -/
theorem audit_conjecture {I : Set ℝ} {f : ℝ → ℝ} (hI : I.OrdConnected)
    (h0 : ∀ x ∈ I, 0 ≤ x) (hinf : ∀ δ > 0, ∃ x ∈ I, 0 < x ∧ x < δ) (hf : ContinuousOn f I)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I) (A : (ℕ → ℝ) → ℕ → ℝ)
    (hA : ∀ (a : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) →
      A a n ∈ I ∧ f (A a n) = (∑ i ∈ range n, f (a i)) / n) :
    (∀ a : ℕ → ℝ, (∀ i, a i ∈ I) → Summable a → Summable fun n => A a (n + 1)) ↔
    ∃ ε ∈ I, 0 < ε ∧ ∃ C : ℝ, ∀ a : ℕ → ℝ, (∀ i, 0 < a i ∧ a i < ε) → Summable a →
      Summable (fun n => A a (n + 1)) ∧ ∑' n, A a (n + 1) ≤ C * ∑' n, a n := by
  have hinj : Set.InjOn f I := hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hsub : ∀ ε ∈ I, ∀ y, 0 < y ∧ y < ε → y ∈ I := fun ε hε y hy => by
    obtain ⟨z, hz, -, hzy⟩ := hinf y hy.1
    exact hI.out hz hε ⟨hzy.le, hy.2.le⟩
  have e : ∀ a : ℕ → ℝ, (∀ i, a i ∈ I) →
      (fun n : ℕ => A a (n + 1)) = fun n => OAMD.WeakHardy.qam f I a (n + 1) := fun a ha => by
    funext n
    obtain ⟨h1, h2⟩ := hA a (n + 1) n.succ_pos ha
    obtain ⟨h3, h4⟩ := OAMD.WeakHardy.qam_spec hI hf ha n.succ_pos
    exact hinj h1 h3 (h2.trans h4.symm)
  have h := OAMD.WeakHardy.conjecture hI h0 hinf hf hm
  constructor
  · intro hw
    obtain ⟨ε, hε, hε0, C, hC⟩ := h.1 fun a ha hs => by have := hw a ha hs; rwa [e a ha] at this
    refine ⟨ε, hε, hε0, C, fun a ha hs => ?_⟩
    rw [e a fun i => hsub ε hε _ (ha i)]
    exact hC a ha hs
  · rintro ⟨ε, hε, hε0, C, hC⟩ a ha hs
    rw [e a ha]
    refine h.2 ⟨ε, hε, hε0, C, fun b hb hbs => ?_⟩ a ha hs
    have := hC b hb hbs
    rwa [e b fun i => hsub ε hε _ (hb i)] at this

/-- The hypotheses on `A` can be met. -/
theorem audit_exists {I : Set ℝ} {f : ℝ → ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ∃ A : (ℕ → ℝ) → ℕ → ℝ, ∀ (a : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) →
      A a n ∈ I ∧ f (A a n) = (∑ i ∈ range n, f (a i)) / n :=
  ⟨OAMD.WeakHardy.qam f I, fun _ _ hn ha => OAMD.WeakHardy.qam_spec hI hf ha hn⟩

/-- **Theorem 1.** The four hypotheses `between`, `mono`, `symm`, `rep` say that `M` is a symmetric,
nondecreasing, repetition invariant mean on the interval `I ⊆ (0,∞)`. -/
theorem audit_general {I : Set ℝ} (hI : I.OrdConnected) (hpos : ∀ x ∈ I, 0 < x)
    (hinf : ∀ δ > 0, ∃ x ∈ I, x < δ) (M : (ℕ → ℝ) → ℕ → ℝ)
    (between : ∀ (a : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) → ∀ x ∈ I, ∀ y ∈ I,
      (∀ i < n, x ≤ a i ∧ a i ≤ y) → x ≤ M a n ∧ M a n ≤ y)
    (mono : ∀ (a b : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, a i ∈ I) → (∀ i, b i ∈ I) →
      (∀ i < n, a i ≤ b i) → M a n ≤ M b n)
    (symm : ∀ (a b : ℕ → ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n → (∀ i, a i ∈ I) →
      (∀ i, b i ∈ I) → (∀ i : Fin n, b i = a (σ i)) → M a n = M b n)
    (rep : ∀ (a : ℕ → ℝ) (n m : ℕ), 0 < n → 0 < m → (∀ i, a i ∈ I) →
      M (fun i => a (i / m)) (n * m) = M a n)
    (weak : ∀ a : ℕ → ℝ, (∀ i, a i ∈ I) → Summable a → Summable fun n => M a (n + 1)) :
    ∃ ε ∈ I, ∃ C : ℝ, ∀ a : ℕ → ℝ, (∀ i, 0 < a i ∧ a i < ε) → Summable a →
      Summable (fun n => M a (n + 1)) ∧ ∑' n, M a (n + 1) ≤ C * ∑' n, a n :=
  OAMD.WeakHardy.exists_isHardyOn hI hpos hinf ⟨between, mono, symm, rep⟩ weak

/-- **Corollary 3.** For a homogeneous mean of this kind on `(0,∞)` the two properties coincide. -/
theorem audit_homogeneous (M : (ℕ → ℝ) → ℕ → ℝ)
    (between : ∀ (a : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, 0 < a i) → ∀ x > 0, ∀ y > 0,
      (∀ i < n, x ≤ a i ∧ a i ≤ y) → x ≤ M a n ∧ M a n ≤ y)
    (mono : ∀ (a b : ℕ → ℝ) (n : ℕ), 0 < n → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i < n, a i ≤ b i) → M a n ≤ M b n)
    (symm : ∀ (a b : ℕ → ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n → (∀ i, 0 < a i) →
      (∀ i, 0 < b i) → (∀ i : Fin n, b i = a (σ i)) → M a n = M b n)
    (rep : ∀ (a : ℕ → ℝ) (n m : ℕ), 0 < n → 0 < m → (∀ i, 0 < a i) →
      M (fun i => a (i / m)) (n * m) = M a n)
    (hom : ∀ (a : ℕ → ℝ) (n : ℕ) (t : ℝ), 0 < n → 0 < t → (∀ i, 0 < a i) →
      M (fun i => t * a i) n = t * M a n) :
    (∃ C : ℝ, ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Summable a →
      Summable (fun n => M a (n + 1)) ∧ ∑' n, M a (n + 1) ≤ C * ∑' n, a n) ↔
    ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Summable a → Summable fun n => M a (n + 1) :=
  OAMD.WeakHardy.isHardyOn_iff_of_homogeneous (M := M) ⟨between, mono, symm, rep⟩ hom

/-- Sanity check: the weak Hardy property is not automatic. The arithmetic mean on `(0,∞)` does not
have it. -/
theorem audit_arithmetic : ¬ ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Summable a →
    Summable fun n : ℕ => (∑ i ∈ range (n + 1), a i) / ((n + 1 : ℕ) : ℝ) := by
  intro h
  have h1 := h (fun i => (1 / 2 : ℝ) ^ i) (fun i => by positivity) summable_geometric_two
  have h2 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := single_le_sum (f := fun i => (1 / 2 : ℝ) ^ i) (s := range (n + 1))
      (fun i _ => by positivity) (mem_range.2 n.succ_pos)
    simpa using this
  have ht := h2.hasSum.tendsto_sum_nat
  have ht2 := (ht.comp (Filter.tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n))
    Filter.tendsto_id)).sub ht
  rw [sub_self] at ht2
  have h3 : (1 / 2 : ℝ) ≤ 0 := by
    refine ge_of_tendsto ht2 (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    rw [← sum_range_add_sum_Ico _ (show N ≤ 2 * N by omega), add_sub_cancel_left]
    calc (1 / 2 : ℝ) = ∑ _i ∈ Ico N (2 * N), ((2 * N : ℕ) : ℝ)⁻¹ := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N - N = N by omega]
          push_cast; field_simp
      _ ≤ _ := sum_le_sum fun i hi => by
          have := (mem_Ico.1 hi).2
          exact inv_anti₀ (by positivity) (by exact_mod_cast this)
  norm_num at h3

#print axioms audit_conjecture
#print axioms audit_exists
#print axioms audit_general
#print axioms audit_homogeneous
#print axioms audit_arithmetic
