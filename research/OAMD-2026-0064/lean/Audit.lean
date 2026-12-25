import Main
open Finset OAMD.Reversible

/-! The statements below are written out from scratch. The first two theorems link the definitions
of this study to written-out formulas. The examples after them use no definition of this study,
except in the last section, where the short names are unfolded for comparison. -/

/-- The polynomial `V n` with the sum written from `1` to `n - 1`. -/
theorem V_form (n : ℕ) (x : ℝ) :
    V n x = n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k := by
  unfold V
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_range_succ]
    have z : (((m + 1 : ℕ) : ℝ) - (m + 1)) = 0 := by push_cast; ring
    rw [z, zero_mul, add_zero]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k]; push_cast; ring

/-- The two polynomials and the largest value of their quotient determine the factor. -/
theorem factor_form (n : ℕ) (v d : ℝ → ℝ) (c : ℝ)
    (hv : ∀ x, v x = n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k)
    (hd : ∀ x, d x = n * (1 - x ^ 2) + x ^ 2 * v x)
    (hc : IsGreatest ((fun x => v x / d x) '' Set.Icc 0 1) c) :
    v = V n ∧ d = D n ∧ c = revFactor n := by
  have e1 : v = V n := funext fun x => by rw [hv, V_form]
  have e2 : d = D n := funext fun x => by rw [hd, e1, D]
  exact ⟨e1, e2, by rw [e1, e2] at hc; exact hc.csSup_eq.symm⟩

/-- The largest value `c` exists for every `n ≥ 1`, so the hypothesis `hc` below can be met. -/
example (n : ℕ) (hn : 0 < n) : ∃ c, IsGreatest ((fun x : ℝ =>
    (n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k) /
      (n * (1 - x ^ 2) + x ^ 2 * (n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k))) ''
    Set.Icc 0 1) c := by
  refine ⟨revFactor n, ?_⟩
  simp only [← V_form]
  exact revFactor_isGreatest n hn

/-- **The bound, and equality, for finite chains, with every sum written out.** `p` is a stationary law of
the transition matrix `P`, and `p s * P s t = p t * P t s` is reversibility. A path `ω` lists the
states at times `0, …, n`. The copy `y i` is drawn from the row `P (ω i)` that also produced the
state at time `i + 1`, independently given the path. -/
example (n : ℕ) (hn : 1 < n) (v d : ℝ → ℝ) (c : ℝ)
    (hv : ∀ x, v x = n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k)
    (hd : ∀ x, d x = n * (1 - x ^ 2) + x ^ 2 * v x)
    (hc : IsGreatest ((fun x => v x / d x) '' Set.Icc 0 1) c) :
    ∃ z, 0 < z ∧ z < 1 ∧ v z = c * d z ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, v x = c * d x → x = z) ∧
    ∀ (S : Type) [Fintype S] (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ),
      (∀ s t, 0 ≤ P s t) → (∀ s, ∑ t, P s t = 1) →
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → (∀ t, ∑ s, p s * P s t = p t) →
      (∀ s t, p s * P s t = p t * P t s) →
      let w : (Fin (n + 1) → S) → ℝ :=
        fun ω => p (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)
      let u : (Fin (n + 1) → S) × (Fin n → S) → ℝ :=
        fun q => w q.1 * ∏ i : Fin n, P (q.1 i.castSucc) (q.2 i)
      let varX : ℝ := ∑ ω, w ω *
        ((∑ i : Fin n, f (ω i.succ)) - ∑ ω', w ω' * ∑ i : Fin n, f (ω' i.succ)) ^ 2
      let varY : ℝ := ∑ q, u q *
        ((∑ i : Fin n, f (q.2 i)) - ∑ q', u q' * ∑ i : Fin n, f (q'.2 i)) ^ 2
      let g : S → ℝ := fun s => f s - ∑ t, p t * f t
      let Pg : S → ℝ := fun s => ∑ t, P s t * g t
      let PPg : S → ℝ := fun s => ∑ t, P s t * Pg t
      varX ≤ c * varY ∧
      (varX = c * varY ↔ if Even n then ∀ s, p s ≠ 0 → PPg s + (1 - z) * Pg s - z * g s = 0
        else ∀ s, p s ≠ 0 → Pg s = z * g s) := by
  obtain ⟨rfl, rfl, rfl⟩ := factor_form n v d c hv hd hc
  obtain ⟨z, h0, h1, he, hu, heq⟩ := equality_iff n hn
  refine ⟨z, h0, h1, he, hu, ?_⟩
  intro S _ p P f hP hP1 hp hp1 hpP hr
  exact ⟨reversible_bound ⟨hP, hP1⟩ ⟨hp, hp1, hpP⟩ hr f n (by omega),
    heq ⟨hP, hP1⟩ ⟨hp, hp1, hpP⟩ hr f⟩

/-- **The factor is reached** by a stationary reversible finite chain, some power of whose transition
matrix is entrywise positive. -/
example (n : ℕ) (hn : 0 < n) (v d : ℝ → ℝ) (c : ℝ)
    (hv : ∀ x, v x = n + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * x ^ k)
    (hd : ∀ x, d x = n * (1 - x ^ 2) + x ^ 2 * v x)
    (hc : IsGreatest ((fun x => v x / d x) '' Set.Icc 0 1) c) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ),
      (∀ s t, 0 ≤ P s t) ∧ (∀ s, ∑ t, P s t = 1) ∧
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ (∀ t, ∑ s, p s * P s t = p t) ∧
      (∀ s t, p s * P s t = p t * P t s) ∧
      (∃ N, 0 < N ∧ ∀ s t, 0 < (Matrix.of P ^ N) s t) ∧
      let w : (Fin (n + 1) → S) → ℝ :=
        fun ω => p (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)
      let u : (Fin (n + 1) → S) × (Fin n → S) → ℝ :=
        fun q => w q.1 * ∏ i : Fin n, P (q.1 i.castSucc) (q.2 i)
      let varX : ℝ := ∑ ω, w ω *
        ((∑ i : Fin n, f (ω i.succ)) - ∑ ω', w ω' * ∑ i : Fin n, f (ω' i.succ)) ^ 2
      let varY : ℝ := ∑ q, u q *
        ((∑ i : Fin n, f (q.2 i)) - ∑ q', u q' * ∑ i : Fin n, f (q'.2 i)) ^ 2
      0 < varY ∧ varX = c * varY := by
  obtain ⟨rfl, rfl, rfl⟩ := factor_form n v d c hv hd hc
  obtain ⟨C, hC, h⟩ := (sharp_factor n hn).1
  exact ⟨C.State, C.fintype, C.decEq, C.law, C.step, C.observable, C.stochastic.1,
    C.stochastic.2, C.stationary.1, C.stationary.2.1, C.stationary.2.2, C.reversible, C.primitive,
    hC, ((eq_div_iff hC.ne').mp h).symm⟩

/-- **Two terms, without any reference to the polynomials.** The variances of `f(S₁) + f(S₂)` and of
the sum of its two copies. -/
example (S : Type) [Fintype S] (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ)
    (hP : ∀ s t, 0 ≤ P s t) (hP1 : ∀ s, ∑ t, P s t = 1)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (hpP : ∀ t, ∑ s, p s * P s t = p t)
    (hr : ∀ s t, p s * P s t = p t * P t s) :
    let w : (Fin 3 → S) → ℝ := fun ω => p (ω 0) * ∏ i : Fin 2, P (ω i.castSucc) (ω i.succ)
    let u : (Fin 3 → S) × (Fin 2 → S) → ℝ :=
      fun q => w q.1 * ∏ i : Fin 2, P (q.1 i.castSucc) (q.2 i)
    let varX : ℝ := ∑ ω, w ω *
      ((∑ i : Fin 2, f (ω i.succ)) - ∑ ω', w ω' * ∑ i : Fin 2, f (ω' i.succ)) ^ 2
    let varY : ℝ := ∑ q, u q *
      ((∑ i : Fin 2, f (q.2 i)) - ∑ q', u q' * ∑ i : Fin 2, f (q'.2 i)) ^ 2
    varX ≤ 4 / 3 * varY :=
  two_term_bound ⟨hP, hP1⟩ ⟨hp, hp1, hpP⟩ hr f

/-- For two terms the largest value of the quotient is `4/3`. -/
example : IsGreatest ((fun x : ℝ => (2 + 2 * x) / (2 + 2 * x ^ 3)) '' Set.Icc 0 1) (4 / 3) := by
  have h := revFactor_isGreatest 2 two_pos
  rw [revFactor_two] at h
  have e : (fun x : ℝ => (2 + 2 * x) / (2 + 2 * x ^ 3)) = fun x => V 2 x / D 2 x := by
    funext x
    have e1 : V 2 x = 2 + 2 * x := by simp [V, sum_range_succ]; ring
    have e2 : D 2 x = 2 + 2 * x ^ 3 := by rw [D, e1]; push_cast; ring
    rw [e1, e2]
  rw [e]; exact h

/-! The names used in the headline theorems, unfolded. -/

example (n : ℕ) : IsGreatest (ratios n) (revFactor n) ↔
    (∃ C : ReversibleChain, 0 < C.copy n ∧ revFactor n = C.original n / C.copy n) ∧
    ∀ r, (∃ C : ReversibleChain, 0 < C.copy n ∧ r = C.original n / C.copy n) →
      r ≤ revFactor n := Iff.rfl
example (n : ℕ) (hn : 0 < n) : IsGreatest (ratios n) (revFactor n) := sharp_factor n hn
example : IsGreatest (ratios 2) (4 / 3) := two_terms

#print axioms reversible_bound
#print axioms sharp_factor
#print axioms two_terms
#print axioms exists_unique_max
#print axioms equality_iff
