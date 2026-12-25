import Main
open Finset OAMD.Tangent

/-! The statements below are written out from scratch. Four of them, before the last section, use
names of this study: the exact constant with memory `m` uses `ErgodicChain`, `varOriginal` and
`varCopy`, and the three special values use `memFactor`. The last section unfolds `factor`,
`varOriginal`, `varCopy` and `memFactor`, and then repeats the headline theorems with the short
names of Main.lean. -/

/-- General processes. `A t` are the forecasts and `Z t` the innovations of a centered process,
as vectors of a real semi-inner product space, for all integer times. The innovations are
orthogonal with the same second moment `s`, a forecast is orthogonal to present and future
innovations, and the covariance of `A i` and `Z j` depends on `i - j` only. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (A Z : ℤ → E) (s : ℝ)
    (innovation : ∀ i j, inner ℝ (Z i) (Z j) = if i = j then s else 0)
    (predictable : ∀ i j, i ≤ j → inner ℝ (A i) (Z j) = 0)
    (stationary : ∀ i j, inner ℝ (A (i + 1)) (Z (j + 1)) = inner ℝ (A i) (Z j)) (n : ℕ) :
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 ≤
        (1 + Real.sqrt (1 - 1 / (n : ℝ))) * (‖∑ t ∈ range n, A t‖ ^ 2 + n * s) ∧
    (1 < n → 0 < ‖∑ t ∈ range n, A t‖ ^ 2 + n * s →
      ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 <
        (1 + Real.sqrt (1 - 1 / (n : ℝ))) * (‖∑ t ∈ range n, A t‖ ^ 2 + n * s)) :=
  have h : SecondOrder A Z s := ⟨innovation, predictable, stationary⟩
  ⟨h.bound n, h.strict n⟩

/-- The exact gap in the bound, for `n = k + 1` terms. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (A Z : ℤ → E) (s : ℝ)
    (innovation : ∀ i j, inner ℝ (Z i) (Z j) = if i = j then s else 0)
    (predictable : ∀ i j, i ≤ j → inner ℝ (A i) (Z j) = 0)
    (stationary : ∀ i j, inner ℝ (A (i + 1)) (Z (j + 1)) = inner ℝ (A i) (Z j)) (k : ℕ) :
    Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) *
      ((1 + Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ))) *
          (‖∑ t ∈ range (k + 1), A t‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * s) -
        ‖∑ t ∈ range (k + 1), (A t + Z t)‖ ^ 2) =
      ‖Real.sqrt (1 - 1 / ((k + 1 : ℕ) : ℝ)) • ∑ t ∈ range (k + 1), A t -
        ∑ t ∈ range k, Z t‖ ^ 2 :=
  SecondOrder.remainder ⟨innovation, predictable, stationary⟩ k

/-- General processes whose forecasts are orthogonal to all innovations more than `m` steps
back, with the constant written out. `L r` is the number of integers from `1` to `n+m-1`
that are congruent to `r` modulo `n`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (A Z : ℤ → E) (s : ℝ)
    (innovation : ∀ i j, inner ℝ (Z i) (Z j) = if i = j then s else 0)
    (predictable : ∀ i j, i ≤ j → inner ℝ (A i) (Z j) = 0)
    (stationary : ∀ i j, inner ℝ (A (i + 1)) (Z (j + 1)) = inner ℝ (A i) (Z j))
    (n m : ℕ) (hm : 0 < m)
    (memory : ∀ t d : ℤ, m < d → inner ℝ (A t) (Z (t - d)) = 0) :
    let L : ℕ → ℝ := fun r => ((1 + (n + m - 1 - r) / n : ℕ) : ℝ)
    let H : ℝ := ∑ r ∈ Icc 1 (n - 1), 1 / L r
    ‖∑ t ∈ range n, (A t + Z t)‖ ^ 2 ≤
      (1 + Real.sqrt (1 - (1 + H / (1 + L n * H)) / n)) *
        (‖∑ t ∈ range n, A t‖ ^ 2 + n * s) :=
  SecondOrder.memory_bound ⟨innovation, predictable, stationary⟩ n m hm memory

/-- The meaning of the counts `L r`. -/
example (n m r : ℕ) (hm : 0 < m) (h1 : 1 ≤ r) (h2 : r ≤ n) :
    ((Icc 1 (n + m - 1)).filter fun j => j % n = r % n).card = 1 + (n + m - 1 - r) / n := by
  have hn : 0 < n := by omega
  have e : (Icc 1 (n + m - 1)).filter (fun j => j % n = r % n) =
      (range (1 + (n + m - 1 - r) / n)).image fun q => r + n * q := by
    ext j
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have hle : r ≤ j := by
        by_contra hlt
        have hj : j % n = j := Nat.mod_eq_of_lt (by omega)
        rcases h2.eq_or_lt with h | h
        · rw [h, Nat.mod_self, hj] at c; omega
        · rw [Nat.mod_eq_of_lt h, hj] at c; omega
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp (Eq.symm c)
      refine ⟨q, ?_, by omega⟩
      have : q ≤ (n + m - 1 - r) / n := (Nat.le_div_iff_mul_le hn).mpr (by
        rw [Nat.mul_comm]; omega)
      omega
    · rintro ⟨q, hq, rfl⟩
      have : q * n ≤ n + m - 1 - r := (Nat.le_div_iff_mul_le hn).mp (by omega)
      rw [Nat.mul_comm] at this
      exact ⟨⟨by omega, by omega⟩, Nat.add_mul_mod_self_left r n q⟩
  rw [e, card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hn (by
    simpa using h), card_range]

/-- Finite Markov chains, with every sum written out. `p` is a stationary law of the transition
matrix `P`. A path `ω` lists the states at times `0, …, n`. The copy `y i` is drawn from the row
`P (ω i)` that also produced the state at time `i + 1`, independently given the path. -/
example {S : Type*} [Fintype S] (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (n : ℕ)
    (hP : ∀ s t, 0 ≤ P s t) (hP1 : ∀ s, ∑ t, P s t = 1)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (hpP : ∀ t, ∑ s, p s * P s t = p t) :
    let w : (Fin (n + 1) → S) → ℝ :=
      fun ω => p (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)
    let v : (Fin (n + 1) → S) × (Fin n → S) → ℝ :=
      fun q => w q.1 * ∏ i : Fin n, P (q.1 i.castSucc) (q.2 i)
    let varX : ℝ := ∑ ω, w ω *
      ((∑ i : Fin n, f (ω i.succ)) - ∑ ω', w ω' * ∑ i : Fin n, f (ω' i.succ)) ^ 2
    let varY : ℝ := ∑ q, v q *
      ((∑ i : Fin n, f (q.2 i)) - ∑ q', v q' * ∑ i : Fin n, f (q'.2 i)) ^ 2
    varX ≤ (1 + Real.sqrt (1 - 1 / (n : ℝ))) * varY ∧
      (1 < n → 0 < varY → varX < (1 + Real.sqrt (1 - 1 / (n : ℝ))) * varY) :=
  ⟨markov_bound ⟨hP, hP1⟩ ⟨hp, hp1, hpP⟩ f n, markov_strict ⟨hP, hP1⟩ ⟨hp, hp1, hpP⟩ f n⟩

/-- Sharpness over finite Markov chains: for every smaller constant `c` there is a stationary
finite chain, some power of whose transition matrix is entrywise positive, that violates it. -/
example (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : c < 1 + Real.sqrt (1 - 1 / (n : ℝ))) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ),
      (∀ s t, 0 ≤ P s t) ∧ (∀ s, ∑ t, P s t = 1) ∧
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ (∀ t, ∑ s, p s * P s t = p t) ∧
      (∃ N, 0 < N ∧ ∀ s t, 0 < (Matrix.of P ^ N) s t) ∧
      let w : (Fin (n + 1) → S) → ℝ :=
        fun ω => p (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)
      let v : (Fin (n + 1) → S) × (Fin n → S) → ℝ :=
        fun q => w q.1 * ∏ i : Fin n, P (q.1 i.castSucc) (q.2 i)
      let varX : ℝ := ∑ ω, w ω *
        ((∑ i : Fin n, f (ω i.succ)) - ∑ ω', w ω' * ∑ i : Fin n, f (ω' i.succ)) ^ 2
      let varY : ℝ := ∑ q, v q *
        ((∑ i : Fin n, f (q.2 i)) - ∑ q', v q' * ∑ i : Fin n, f (q'.2 i)) ^ 2
      0 < varY ∧ c * varY < varX := by
  obtain ⟨r, ⟨C, hC, rfl⟩, hr⟩ := (lt_isLUB_iff (sharp_factor n hn)).mp hc
  exact ⟨C.State, C.fintype, C.decEq, C.law, C.step, C.observable, C.stochastic.1,
    C.stochastic.2, C.stationary.1, C.stationary.2.1, C.stationary.2.2, C.primitive, hC,
    (lt_div_iff₀ hC).mp hr⟩

/-- Exact constant with forecast memory `m`, over finite Markov chains: the bound and a chain
that attains it. The memory condition says that the forecast made from the state at time `d`
is uncorrelated with the innovation at time `1` whenever `d > m`. -/
example (n m : ℕ) (hn : 1 < n) (hm : 0 < m) :
    let L : ℕ → ℝ := fun r => ((1 + (n + m - 1 - r) / n : ℕ) : ℝ)
    let H : ℝ := ∑ r ∈ Icc 1 (n - 1), 1 / L r
    let best : ℝ := 1 + Real.sqrt (1 - (1 + H / (1 + L n * H)) / n)
    let memory : ∀ (S : Type) [Fintype S], (S → ℝ) → (S → S → ℝ) → (S → ℝ) → Prop :=
      fun S _ p P f => ∀ d, m < d →
        ∑ ω : Fin (d + 1) → S, (p (ω 0) * ∏ i : Fin d, P (ω i.castSucc) (ω i.succ)) *
          ((∑ t, P (ω (Fin.last d)) t * f t) * (f (ω 1) - ∑ t, P (ω 0) t * f t)) = 0
    (∀ C : ErgodicChain, memory C.State C.law C.step C.observable →
      varOriginal C.law C.step C.observable n ≤ best * varCopy C.law C.step C.observable n) ∧
    ∃ C : ErgodicChain, memory C.State C.law C.step C.observable ∧
      0 < varCopy C.law C.step C.observable n ∧
      varOriginal C.law C.step C.observable n = best * varCopy C.law C.step C.observable n := by
  intro L H best memory
  constructor
  · intro C hC
    exact markov_memory_bound C.stochastic C.stationary C.observable n m hm hC
  · obtain ⟨C, h1, h2, h3⟩ := (memory_factor n m hn hm).1
    exact ⟨C, h1, h2, ((eq_div_iff h2.ne').mp h3).symm⟩

/-- The constant above in closed form, with `p = ⌈m / n⌉`. -/
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    let L : ℕ → ℝ := fun r => ((1 + (n + m - 1 - r) / n : ℕ) : ℝ)
    let H : ℝ := ∑ r ∈ Icc 1 (n - 1), 1 / L r
    let p : ℝ := ((m + n - 1) / n : ℕ)
    1 + Real.sqrt (1 - (1 + H / (1 + L n * H)) / n) =
      1 + Real.sqrt (1 - (1 + (p * (2 * n - 1) - m) / (p * (2 * p * n - m + 1))) / n) :=
  memFactor_closed n m _ hn hm rfl

/-- Three special values of the finite-memory factor. -/
example (n : ℕ) (hn : 0 < n) : memFactor n 1 = 2 - 1 / n := memFactor_one n hn
example (m : ℕ) (hm : 0 < m) : memFactor 2 m = 1 + Real.sqrt ((m : ℝ) / (2 * m + 2)) :=
  memFactor_two m hm
example (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    memFactor n (q * n) = 1 + Real.sqrt ((1 - 1 / (n : ℝ)) * ((q * n) / (q * n + 1))) :=
  memFactor_mul n q hn hq

/-- Four of the names used in the headline theorems, unfolded. -/
example (n : ℕ) : factor n = 1 + Real.sqrt (1 - 1 / (n : ℝ)) := rfl
example {S : Type*} [Fintype S] (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (n : ℕ) :
    varOriginal p P f n =
      ∑ ω : Fin (n + 1) → S, (p (ω 0) * ∏ i : Fin n, P (ω i.castSucc) (ω i.succ)) *
        ((∑ i : Fin n, f (ω i.succ)) -
          ∑ ω' : Fin (n + 1) → S, (p (ω' 0) * ∏ i : Fin n, P (ω' i.castSucc) (ω' i.succ)) *
            ∑ i : Fin n, f (ω' i.succ)) ^ 2 := rfl
example {S : Type*} [Fintype S] (p : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (n : ℕ) :
    varCopy p P f n =
      ∑ q : (Fin (n + 1) → S) × (Fin n → S),
        ((p (q.1 0) * ∏ i : Fin n, P (q.1 i.castSucc) (q.1 i.succ)) *
          ∏ i : Fin n, P (q.1 i.castSucc) (q.2 i)) *
        ((∑ i : Fin n, f (q.2 i)) -
          ∑ q' : (Fin (n + 1) → S) × (Fin n → S),
            ((p (q'.1 0) * ∏ i : Fin n, P (q'.1 i.castSucc) (q'.1 i.succ)) *
              ∏ i : Fin n, P (q'.1 i.castSucc) (q'.2 i)) * ∑ i : Fin n, f (q'.2 i)) ^ 2 := rfl
example (n m : ℕ) :
    memFactor n m = 1 + Real.sqrt (1 - (1 +
      (∑ r ∈ Icc 1 (n - 1), 1 / ((1 + (n + m - 1 - r) / n : ℕ) : ℝ)) /
        (1 + ((1 + (n + m - 1 - n) / n : ℕ) : ℝ) *
          ∑ r ∈ Icc 1 (n - 1), 1 / ((1 + (n + m - 1 - r) / n : ℕ) : ℝ))) / n) := rfl
example (n : ℕ) (hn : 0 < n) : IsLUB (ratios n) (factor n) := sharp_factor n hn
example (n : ℕ) (hn : 1 < n) : factor n ∉ ratios n := factor_not_attained n hn
example (n m : ℕ) (hn : 1 < n) (hm : 0 < m) :
    IsGreatest (memoryRatios n m) (memFactor n m) := memory_factor n m hn hm

#print axioms sharp_factor
#print axioms factor_not_attained
#print axioms memory_factor
#print axioms SecondOrder.bound
#print axioms SecondOrder.strict
#print axioms SecondOrder.memory_bound
