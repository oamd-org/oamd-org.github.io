import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Equal digit sums of all multiples

For a base `b ≥ 2` and positive integers `a, c`: the base-`b` digit sum of `a * n` equals that of `c * n`
for every positive `n` if and only if `a * b ^ i = c * b ^ j` for some `i j`.
-/

namespace OAMD.DigitMul

open Finset

/-- Base-`b` digit sum. -/
def S (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Block multiplier `∑_{i<r} b^(i*J)`. -/
def rep (b J r : ℕ) : ℕ := ∑ i ∈ range r, b ^ (i * J)

lemma rep_succ (b J r : ℕ) : rep b J (r + 1) = 1 + b ^ J * rep b J r := by
  unfold rep
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [zero_mul, pow_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← pow_add]; ring_nf

lemma S_zero (b : ℕ) : S b 0 = 0 := by simp [S]

/-- Blocks of digits add. -/
lemma S_add_mul_pow {b J x : ℕ} (hb : 1 < b) (hx : x < b ^ J) (y : ℕ) :
    S b (x + b ^ J * y) = S b x + S b y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [S_zero]
  have hlen : (Nat.digits b x).length ≤ J := (Nat.digits_length_le_iff hb x).mpr hx
  obtain ⟨k, hk⟩ : ∃ k, J = (Nat.digits b x).length + k := ⟨J - (Nat.digits b x).length, by omega⟩
  have h := Nat.digits_append_zeroes_append_digits (b := b) (k := k) (m := y) (n := x) hb hy
  rw [← hk] at h
  unfold S
  rw [← h]
  simp

lemma S_pow_mul {b : ℕ} (hb : 1 < b) (k m : ℕ) : S b (b ^ k * m) = S b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [S_zero]
  unfold S
  rw [Nat.digits_base_pow_mul hb hm]
  simp

lemma S_one {b : ℕ} (hb : 1 < b) : S b 1 = 1 := by
  unfold S
  rw [Nat.digits_of_lt b 1 one_ne_zero hb]
  simp

lemma S_pow {b : ℕ} (hb : 1 < b) (k : ℕ) : S b (b ^ k) = 1 := by
  have := S_pow_mul hb k 1
  rw [mul_one] at this
  rw [this, S_one hb]

lemma S_eq {b n : ℕ} (hb : 1 < b) (hn : 0 < n) : S b n = n % b + S b (n / b) := by
  unfold S
  rw [Nat.digits_def' hb hn]
  simp

lemma S_pos {b : ℕ} (hb : 1 < b) : ∀ n, 0 < n → 1 ≤ S b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [S_eq hb hn]
    rcases Nat.eq_zero_or_pos (n % b) with h0 | h0
    · have hq : 0 < n / b := by
        rcases Nat.eq_zero_or_pos (n / b) with h | h
        · have := Nat.div_add_mod n b
          rw [h, h0] at this; omega
        · exact h
      have := ih (n / b) (Nat.div_lt_self hn hb) hq
      omega
    · omega

lemma S_eq_one {b : ℕ} (hb : 1 < b) : ∀ n, 0 < n → S b n = 1 → ∃ j, n = b ^ j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h1
    rw [S_eq hb hn] at h1
    have hdm := Nat.div_add_mod n b
    rcases Nat.eq_zero_or_pos (n / b) with hq | hq
    · refine ⟨0, ?_⟩
      rw [hq, S_zero] at h1
      rw [hq] at hdm; simp at hdm ⊢; omega
    · have hp := S_pos hb (n / b) hq
      have hr : n % b = 0 := by omega
      obtain ⟨j, hj⟩ := ih (n / b) (Nat.div_lt_self hn hb) hq (by omega)
      refine ⟨j + 1, ?_⟩
      rw [hr, hj] at hdm
      rw [← hdm, pow_succ]; ring

/-- Repetition multiplies the digit sum. -/
lemma S_mul_rep {b J x : ℕ} (hb : 1 < b) (hx : x < b ^ J) : ∀ r, S b (x * rep b J r) = r * S b x := by
  intro r
  induction r with
  | zero => simp [rep, S_zero]
  | succ r ih =>
    rw [rep_succ, mul_add, mul_one, mul_left_comm, S_add_mul_pow hb hx, ih]
    ring

lemma rep_modEq {b J h : ℕ} (hJ : b ^ J ≡ 1 [MOD h]) : ∀ r, rep b J r ≡ r [MOD h] := by
  intro r
  induction r with
  | zero => simp [rep]; rfl
  | succ r ih =>
    rw [rep_succ]
    have := Nat.ModEq.add_left 1 (Nat.ModEq.mul hJ ih)
    simpa [add_comm] using this

lemma geom {b E c2 D : ℕ} (hD : c2 * D + 1 = b ^ E) :
    ∀ m, c2 * D * rep b E m + 1 = b ^ (E * m) := by
  intro m
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [rep_succ, show E * (m + 1) = E * m + E by ring, pow_add, ← ih, ← hD]
    ring

/-- Large exponents with `b ^ J ≡ 1 (mod h)`. -/
lemma exists_exp {b h : ℕ} (hb : 1 < b) (hcop : Nat.Coprime b h) (hh : 0 < h) (X : ℕ) :
    ∃ J, b ^ J ≡ 1 [MOD h] ∧ X < b ^ J := by
  refine ⟨Nat.totient h * X, ?_, ?_⟩
  · rw [pow_mul]
    have := (Nat.ModEq.pow_totient hcop).pow X
    simpa using this
  · have ht : 1 ≤ Nat.totient h := Nat.totient_pos.mpr hh
    calc X < b ^ X := Nat.lt_pow_self hb
      _ ≤ b ^ (Nat.totient h * X) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Every positive integer is a divisor of a power of `b` times a factor coprime to `b`. -/
lemma decomp {b : ℕ} (hb : 1 < b) : ∀ c, 0 < c → ∃ c1 c2 K, c = c1 * c2 ∧ c1 ∣ b ^ K ∧ Nat.Coprime c2 b := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    by_cases hcop : Nat.Coprime c b
    · exact ⟨1, c, 0, by ring, by simp, hcop⟩
    · obtain ⟨p, hp, hpc, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      obtain ⟨c', rfl⟩ := hpc
      have hc' : 0 < c' := Nat.pos_of_mul_pos_left hc
      have hlt : c' < p * c' := by
        have := hp.two_le; nlinarith
      obtain ⟨c1, c2, K, h1, h2, h3⟩ := ih c' hlt hc'
      refine ⟨p * c1, c2, K + 1, by rw [h1]; ring, ?_, h3⟩
      rw [pow_succ, mul_comm (b ^ K) b]
      exact Nat.mul_dvd_mul hpb h2

/-- The key multiplier: if the part `c2` of `c` coprime to `b` does not divide `a`, there are numbers `n`
for which the digit sum of `c * n` stays fixed while that of `a * n` runs through an arithmetic progression. -/
lemma key {b a c1 c2 K : ℕ} (hb : 1 < b) (_ha : 0 < a) (hc1 : c1 ∣ b ^ K) (hcop : Nat.Coprime c2 b)
    (hc2 : 0 < c2) (hna : ¬ c2 ∣ a) : ∃ C0 X d, 1 ≤ d ∧ ∀ m', ∃ n, 0 < n ∧
      S b (c1 * c2 * n) = C0 ∧ S b (a * n) = X + m' * d := by
  obtain ⟨β, hβ⟩ := hc1
  have hβpos : 0 < β := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h, mul_zero] at hβ; exact absurd hβ (by positivity)
    · exact h
  set A := a * β with hA
  have hcopβ : Nat.Coprime c2 β := by
    have : Nat.Coprime c2 (b ^ K) := Nat.Coprime.pow_right K hcop
    rw [hβ] at this
    exact Nat.Coprime.coprime_mul_left_right this
  have hnA : ¬ c2 ∣ A := by
    intro h
    exact hna ((Nat.Coprime.dvd_mul_right hcopβ).mp h)
  set q := A / c2
  set F := A % c2
  have hFpos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnA
    · exact h
  have hFlt : F < c2 := Nat.mod_lt _ hc2
  have hAqF : A = c2 * q + F := (Nat.div_add_mod A c2).symm
  set Q := q * (c2 - 1) + F with hQ
  obtain ⟨E, hE1, hEbig⟩ := exists_exp hb (Nat.Coprime.symm hcop) hc2 (c2 * Q)
  have hbE : 1 ≤ b ^ E := Nat.one_le_pow _ _ (by omega)
  obtain ⟨D, hD⟩ : c2 ∣ b ^ E - 1 := (Nat.modEq_iff_dvd' hbE).mp hE1.symm
  have hD' : c2 * D + 1 = b ^ E := by omega
  have hQD : Q ≤ D := by
    by_contra h
    push Not at h
    have : c2 * (D + 1) ≤ c2 * Q := Nat.mul_le_mul_left _ h
    nlinarith
  have hQpos : 1 ≤ Q := by rw [hQ]; omega
  have hDpos : 1 ≤ D := le_trans hQpos hQD
  set P := F * D with hP
  have hPQ : P + Q < b ^ E := by
    have : P ≤ (c2 - 1) * D := Nat.mul_le_mul_right _ (by omega)
    have h2 : (c2 - 1) * D + D = c2 * D := by
      cases c2 with
      | zero => omega
      | succ k => simp; ring
    omega
  have hPlt : P < b ^ E := by omega
  have hPpos : 0 < P := Nat.mul_pos hFpos (by omega)
  refine ⟨S b (c2 - 1) + 1, S b (P + Q) + S b q, S b P, S_pos hb P hPpos, fun m' => ?_⟩
  set m := m' + 1 with hm
  set T := rep b E m with hT
  have hgeom : c2 * D * T + 1 = b ^ (E * m) := geom hD' m
  set N := D * T + 1 with hN
  have hTpos : 1 ≤ T := by
    rw [hT, hm, rep_succ]; omega
  have hcN : c2 * N = (c2 - 1) + b ^ (E * m) * 1 := by
    rw [hN, mul_add, mul_one, ← mul_assoc]; omega
  refine ⟨β * N, Nat.mul_pos hβpos (by omega), ?_, ?_⟩
  · have hbig : c2 - 1 < b ^ (E * m) := by
      have : b ^ E ≤ b ^ (E * m) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      have : c2 ≤ c2 * Q := Nat.le_mul_of_pos_right _ hQpos
      omega
    have : c1 * c2 * (β * N) = b ^ K * (c2 * N) := by rw [hβ]; ring
    rw [this, S_pow_mul hb, hcN, S_add_mul_pow hb hbig, S_one hb]
  · have hTsplit : T = 1 + b ^ E * rep b E m' := by rw [hT, hm, rep_succ]
    have haN : a * (β * N) = (P * T + Q) + b ^ (E * m) * q := by
      have h1 : a * (β * N) = A * N := by rw [hA]; ring
      rw [h1, hAqF]
      have h2 : (c2 * q + F) * N = q * (c2 * N) + F * N := by ring
      rw [h2, hcN, hN, hP, hQ]
      ring
    have hPTQ : P * T + Q < b ^ (E * m) := by
      have h1 : P * T ≤ (c2 - 1) * D * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have h3 : (c2 - 1) * D * T + D * T = c2 * D * T := by
        cases c2 with
        | zero => omega
        | succ k => simp; ring
      have h4 : D ≤ D * T := Nat.le_mul_of_pos_right _ hTpos
      omega
    rw [haN, S_add_mul_pow hb hPTQ, hTsplit]
    have : P * (1 + b ^ E * rep b E m') + Q = (P + Q) + b ^ E * (P * rep b E m') := by ring
    rw [this, S_add_mul_pow hb hPQ, S_mul_rep hb hPlt]
    ring

/-- Cancelling a common factor coprime to `b`. -/
lemma cancel {b x y h i j : ℕ} (hb : 1 < b) (hcop : Nat.Coprime b h) (hh : 0 < h)
    (H : ∀ n, 0 < n → S b (x * h * n) * b ^ i = S b (y * h * n) * b ^ j) :
    ∀ z, 0 < z → S b (x * z) * b ^ i = S b (y * z) * b ^ j := by
  intro z hz
  obtain ⟨J, hJ1, hJbig⟩ := exists_exp hb hcop hh (x * z + y * z)
  have hdvd : h ∣ rep b J h := by
    have := rep_modEq hJ1 h
    exact (Nat.modEq_zero_iff_dvd).mp (this.trans (by simp [Nat.ModEq]))
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : 1 ≤ rep b J h := by
        obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        rw [hk, rep_succ]; omega
      rw [ht, h0, mul_zero] at this; omega
    · exact h0
  have Hz := H (z * t) (Nat.mul_pos hz htpos)
  have e1 : x * h * (z * t) = (x * z) * rep b J h := by rw [ht]; ring
  have e2 : y * h * (z * t) = (y * z) * rep b J h := by rw [ht]; ring
  rw [e1, e2, S_mul_rep (x := x * z) hb (by omega), S_mul_rep (x := y * z) hb (by omega)] at Hz
  have : h * (S b (x * z) * b ^ i) = h * (S b (y * z) * b ^ j) := by
    rw [← mul_assoc, ← mul_assoc]; exact Hz
  exact Nat.eq_of_mul_eq_mul_left hh this

/-- `x` and `y` differ by a power of `b`: `x * b ^ i = y * b ^ j` for some `i j`. -/
abbrev Rel (b x y : ℕ) : Prop := ∃ i j, x * b ^ i = y * b ^ j

/-- Arithmetic: one case of `ratio`. -/
lemma ratio_lt {b A C X Y K i j p q : ℕ} (hb : 1 < b) (hA : 1 ≤ A)
    (h1 : A * b ^ i = C * b ^ j) (h2 : (X + K * A) * b ^ p = (Y + K * C) * b ^ q)
    (hX : X < K) (hlt : p + j < q + i) : False := by
  obtain ⟨d, hd⟩ : ∃ d, q + i = (p + j) + 1 + d := ⟨q + i - (p + j) - 1, by omega⟩
  have hpow : b ^ (p + j) * b * b ^ d = b ^ q * b ^ i := by
    rw [← pow_succ, ← pow_add, ← pow_add, ← hd]
  have e2 : (X + K * A) * b ^ (p + i) = (Y + K * C) * (b ^ (p + j) * b * b ^ d) := by
    rw [hpow, pow_add, ← mul_assoc, ← mul_assoc, h2]
  have e1 : K * A * b ^ (p + i) = K * C * b ^ (p + j) := by
    rw [pow_add, pow_add]
    calc K * A * (b ^ p * b ^ i) = K * b ^ p * (A * b ^ i) := by ring
      _ = K * b ^ p * (C * b ^ j) := by rw [h1]
      _ = K * C * (b ^ p * b ^ j) := by ring
  have hbd : 2 ≤ b * b ^ d := le_trans hb (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have h3 : (Y + K * C) * b ^ (p + j) * 2 ≤ (Y + K * C) * (b ^ (p + j) * b * b ^ d) := by
    rw [show (Y + K * C) * (b ^ (p + j) * b * b ^ d) = (Y + K * C) * b ^ (p + j) * (b * b ^ d) by ring]
    exact Nat.mul_le_mul_left _ hbd
  have h4 : X * b ^ (p + i) < K * A * b ^ (p + i) := by
    have : X < K * A := lt_of_lt_of_le hX (Nat.le_mul_of_pos_right _ hA)
    exact Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
  have h5 : 0 ≤ Y * b ^ (p + j) := Nat.zero_le _
  nlinarith

/-- Arithmetic: if `A/C` and `(X + K A)/(Y + K C)` are powers of `b` and `K > X, Y`, then `X/Y = A/C`. -/
lemma ratio {b A C X Y K i j p q : ℕ} (hb : 1 < b) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (h1 : A * b ^ i = C * b ^ j) (h2 : (X + K * A) * b ^ p = (Y + K * C) * b ^ q)
    (hX : X < K) (hY : Y < K) : X * b ^ i = Y * b ^ j := by
  rcases lt_trichotomy (p + j) (q + i) with h | h | h
  · exact (ratio_lt hb hA h1 h2 hX h).elim
  · have e2 : (X + K * A) * b ^ (p + i) = (Y + K * C) * b ^ (p + j) := by
      rw [h, pow_add, pow_add, ← mul_assoc, ← mul_assoc, h2]
    have e1 : K * A * b ^ (p + i) = K * C * b ^ (p + j) := by
      rw [pow_add, pow_add]
      calc K * A * (b ^ p * b ^ i) = K * b ^ p * (A * b ^ i) := by ring
        _ = K * b ^ p * (C * b ^ j) := by rw [h1]
        _ = K * C * (b ^ p * b ^ j) := by ring
    have e3 : X * b ^ (p + i) = Y * b ^ (p + j) := by nlinarith
    rw [pow_add, pow_add] at e3
    have : b ^ p * (X * b ^ i) = b ^ p * (Y * b ^ j) := by
      calc b ^ p * (X * b ^ i) = X * (b ^ p * b ^ i) := by ring
        _ = Y * (b ^ p * b ^ j) := e3
        _ = b ^ p * (Y * b ^ j) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) this
  · exact (ratio_lt hb hC h1.symm h2.symm hY (by omega)).elim

/-- If every ratio `S(an)/S(cn)` is a power of `b`, then it is the same power for every `n`. -/
lemma strong_of_weak {b a c : ℕ} (hb : 1 < b) (ha : 0 < a) (hc : 0 < c)
    (H : ∀ n, 0 < n → Rel b (S b (a * n)) (S b (c * n))) :
    ∃ i j, ∀ n, 0 < n → S b (a * n) * b ^ i = S b (c * n) * b ^ j := by
  obtain ⟨i, j, hij⟩ := H 1 one_pos
  rw [mul_one, mul_one] at hij
  refine ⟨i, j, fun u hu => ?_⟩
  set K := S b (a * u) + S b (c * u) + 1 with hK
  obtain ⟨J, -, hJ⟩ := exists_exp hb (Nat.coprime_one_right b) one_pos (a * u + c * u)
  obtain ⟨J', -, hJ'⟩ := exists_exp hb (Nat.coprime_one_right b) one_pos (a + c)
  obtain ⟨p, q, hpq⟩ := H (u + b ^ J * rep b J' K) (by omega)
  have ea : S b (a * (u + b ^ J * rep b J' K)) = S b (a * u) + K * S b a := by
    rw [show a * (u + b ^ J * rep b J' K) = a * u + b ^ J * (a * rep b J' K) by ring,
      S_add_mul_pow (x := a * u) hb (by omega), S_mul_rep (x := a) hb (by omega)]
  have ec : S b (c * (u + b ^ J * rep b J' K)) = S b (c * u) + K * S b c := by
    rw [show c * (u + b ^ J * rep b J' K) = c * u + b ^ J * (c * rep b J' K) by ring,
      S_add_mul_pow (x := c * u) hb (by omega), S_mul_rep (x := c) hb (by omega)]
  rw [ea, ec] at hpq
  exact ratio hb (S_pos hb a ha) (S_pos hb c hc) hij hpq (by omega) (by omega)

/-- The core: a constant ratio `S(an) b^i = S(cn) b^j` forces `a/c` to be a power of `b`. -/
lemma main_of_strong {b a c i j : ℕ} (hb1 : 1 < b) (ha : 0 < a) (hc : 0 < c)
    (H : ∀ n, 0 < n → S b (a * n) * b ^ i = S b (c * n) * b ^ j) : ∃ i j, a * b ^ i = c * b ^ j := by
  obtain ⟨a1, a2, Ka, rfl, ha1, ha2⟩ := decomp hb1 a ha
  obtain ⟨c1, c2, Kc, rfl, hc1, hc2⟩ := decomp hb1 c hc
  have ha2pos : 0 < a2 := Nat.pos_of_mul_pos_left ha
  have hc2pos : 0 < c2 := Nat.pos_of_mul_pos_left hc
  have ha1pos : 0 < a1 := Nat.pos_of_mul_pos_right ha
  have hc1pos : 0 < c1 := Nat.pos_of_mul_pos_right hc
  have hbi : 0 < b ^ i := pow_pos (by omega) _
  have hbj : 0 < b ^ j := pow_pos (by omega) _
  have hca : c2 ∣ a1 * a2 := by
    by_contra hn
    obtain ⟨C0, X, d, hd, hk⟩ := key hb1 ha hc1 hc2 hc2pos hn
    obtain ⟨n0, hn0, e1, e2⟩ := hk 0
    obtain ⟨n1, hn1, f1, f2⟩ := hk 1
    have g0 := H n0 hn0
    have g1 := H n1 hn1
    rw [e1, e2] at g0
    rw [f1, f2] at g1
    have : 0 < d * b ^ i := Nat.mul_pos hd hbi
    nlinarith
  have hac : a2 ∣ c1 * c2 := by
    by_contra hn
    obtain ⟨C0, X, d, hd, hk⟩ := key hb1 hc ha1 ha2 ha2pos hn
    obtain ⟨n0, hn0, e1, e2⟩ := hk 0
    obtain ⟨n1, hn1, f1, f2⟩ := hk 1
    have g0 := H n0 hn0
    have g1 := H n1 hn1
    rw [e1, e2] at g0
    rw [f1, f2] at g1
    have : 0 < d * b ^ j := Nat.mul_pos hd hbj
    nlinarith
  have hcop_c2a1 : Nat.Coprime c2 a1 :=
    Nat.Coprime.coprime_dvd_right ha1 (Nat.Coprime.pow_right Ka hc2)
  have hcop_a2c1 : Nat.Coprime a2 c1 :=
    Nat.Coprime.coprime_dvd_right hc1 (Nat.Coprime.pow_right Kc ha2)
  have h1 : c2 ∣ a2 := (Nat.Coprime.dvd_mul_left hcop_c2a1).mp hca
  have h2 : a2 ∣ c2 := (Nat.Coprime.dvd_mul_left hcop_a2c1).mp hac
  have heq : a2 = c2 := Nat.dvd_antisymm h2 h1
  subst heq
  have Hc := cancel hb1 (Nat.Coprime.symm ha2) ha2pos (x := a1) (y := c1) H
  obtain ⟨β, hβ⟩ := hc1
  obtain ⟨α, hα⟩ := ha1
  have hβpos : 0 < β := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h, mul_zero] at hβ; exact absurd hβ (pow_pos (by omega) _).ne'
    · exact h
  have hαpos : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · rw [h, mul_zero] at hα; exact absurd hα (pow_pos (by omega) _).ne'
    · exact h
  have hw1 := Hc β hβpos
  rw [← hβ, S_pow hb1, one_mul] at hw1
  have hw2 := Hc (β * (α * c1)) (Nat.mul_pos hβpos (Nat.mul_pos hαpos hc1pos))
  have e1 : a1 * (β * (α * c1)) = b ^ (Ka + Kc) := by rw [pow_add, hα, hβ]; ring
  have e2 : c1 * (β * (α * c1)) = b ^ Kc * (α * c1) := by rw [hβ]; ring
  rw [e1, e2, S_pow hb1, S_pow_mul hb1, one_mul] at hw2
  have hs := S_pos hb1 (α * c1) (Nat.mul_pos hαpos hc1pos)
  have hle : b ^ j ≤ b ^ i := by rw [hw2]; exact Nat.le_mul_of_pos_left _ hs
  have hx1 : S b (a1 * β) = 1 := by
    have hpos := S_pos hb1 (a1 * β) (Nat.mul_pos ha1pos hβpos)
    by_contra hne
    have h2' : 2 ≤ S b (a1 * β) := by omega
    have : 2 * b ^ i ≤ S b (a1 * β) * b ^ i := Nat.mul_le_mul_right _ h2'
    omega
  obtain ⟨e, he⟩ := S_eq_one hb1 (a1 * β) (Nat.mul_pos ha1pos hβpos) hx1
  refine ⟨Kc, e, ?_⟩
  rw [hβ]
  calc a1 * a2 * (c1 * β) = (a1 * β) * a2 * c1 := by ring
    _ = b ^ e * a2 * c1 := by rw [he]
    _ = c1 * a2 * b ^ e := by ring

/-- Multiplying by a power of `b` does not change the digit sum. -/
lemma S_mul_eq {b a c i j : ℕ} (hb : 1 < b) (hij : a * b ^ i = c * b ^ j) (n : ℕ) :
    S b (a * n) = S b (c * n) := by
  have e1 := S_pow_mul hb i (a * n)
  have e2 := S_pow_mul hb j (c * n)
  have : b ^ i * (a * n) = b ^ j * (c * n) := by
    calc b ^ i * (a * n) = (a * b ^ i) * n := by ring
      _ = (c * b ^ j) * n := by rw [hij]
      _ = b ^ j * (c * n) := by ring
  rw [← e1, ← e2, this]

/-- One application of the digit sum, with block repetition. -/
lemma iter_step {b a c m : ℕ} (hb : 1 < b)
    (H : ∀ n, 0 < n → (S b)^[m + 1] (a * n) = (S b)^[m + 1] (c * n)) (n : ℕ) (hn : 0 < n) :
    ∀ k, 0 < k → (S b)^[m] (S b (a * n) * k) = (S b)^[m] (S b (c * n) * k) := by
  intro k hk
  have h1 : ∀ x, (S b)^[m + 1] x = (S b)^[m] (S b x) := fun x => Function.iterate_succ_apply (S b) m x
  obtain ⟨J, -, hJ⟩ := exists_exp hb (Nat.coprime_one_right b) one_pos (a * n + c * n)
  have hR : 0 < rep b J k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [rep_succ]; omega
  have := H (n * rep b J k) (Nat.mul_pos hn hR)
  rw [h1, h1, ← mul_assoc, ← mul_assoc, S_mul_rep (x := a * n) hb (by omega),
    S_mul_rep (x := c * n) hb (by omega)] at this
  rwa [mul_comm k, mul_comm k] at this

/-- Induction on the number of iterations. -/
theorem iter_main (b : ℕ) (hb : 1 < b) : ∀ m a c, 0 < a → 0 < c →
    (∀ n, 0 < n → (S b)^[m] (a * n) = (S b)^[m] (c * n)) → ∃ i j, a * b ^ i = c * b ^ j := by
  intro m
  induction m with
  | zero =>
    intro a c _ _ H
    have := H 1 one_pos
    simp only [Function.iterate_zero_apply, mul_one] at this
    exact ⟨0, 0, by rw [this]⟩
  | succ m ih =>
    intro a c ha hc H
    have weak : ∀ n, 0 < n → Rel b (S b (a * n)) (S b (c * n)) := fun n hn =>
      ih _ _ (S_pos hb _ (Nat.mul_pos ha hn)) (S_pos hb _ (Nat.mul_pos hc hn)) (iter_step hb H n hn)
    obtain ⟨i, j, hs⟩ := strong_of_weak hb ha hc weak
    exact main_of_strong hb ha hc hs

/-- **Main theorem.** For `b ≥ 2`, `m ≥ 1` and positive `a, c`: the `m`-fold iterated base-`b` digit sums of
`a n` and `c n` agree for every positive `n` if and only if `a * b ^ i = c * b ^ j` for some `i j`. -/
theorem iterate_digitSum_mul_eq_iff (b m a c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (ha : 0 < a) (hc : 0 < c) :
    (∀ n, 0 < n → (fun x => (Nat.digits b x).sum)^[m] (a * n) =
        (fun x => (Nat.digits b x).sum)^[m] (c * n)) ↔
      ∃ i j, a * b ^ i = c * b ^ j := by
  have hb1 : 1 < b := by omega
  have hS : (fun x => (Nat.digits b x).sum) = S b := rfl
  rw [hS]
  constructor
  · intro H; exact iter_main b hb1 m a c ha hc H
  · rintro ⟨i, j, hij⟩ n _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : ∀ x, (S b)^[m' + 1] x = (S b)^[m'] (S b x) := fun x => Function.iterate_succ_apply (S b) m' x
    rw [h1, h1, S_mul_eq hb1 hij n]

/-- The case `m = 1`. -/
theorem digitSum_mul_eq_iff (b a c : ℕ) (hb : 2 ≤ b) (ha : 0 < a) (hc : 0 < c) :
    (∀ n, 0 < n → (Nat.digits b (a * n)).sum = (Nat.digits b (c * n)).sum) ↔
      ∃ i j, a * b ^ i = c * b ^ j := by
  have := iterate_digitSum_mul_eq_iff b 1 a c hb le_rfl ha hc
  simpa only [Function.iterate_one] using this

/-- The question as printed has a negative answer for every `m ≥ 1` and every base: `a = 1`, `c = b`. -/
theorem question_as_printed_false (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ¬ ∀ a c, 0 < a → 0 < c → (∀ n, 0 < n → (fun x => (Nat.digits b x).sum)^[m] (a * n) =
        (fun x => (Nat.digits b x).sum)^[m] (c * n)) → a = c := by
  intro H
  have h := H 1 b one_pos (by omega)
    ((iterate_digitSum_mul_eq_iff b m 1 b hb hm one_pos (by omega)).mpr ⟨1, 0, by ring⟩)
  omega

/-- Among numbers not divisible by `b`, the answer to the printed question is yes. -/
theorem iterate_digitSum_mul_eq_iff_of_not_dvd (b m a c : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (ha : 0 < a)
    (hc : 0 < c) (hba : ¬ b ∣ a) (hbc : ¬ b ∣ c) :
    (∀ n, 0 < n → (fun x => (Nat.digits b x).sum)^[m] (a * n) =
        (fun x => (Nat.digits b x).sum)^[m] (c * n)) ↔ a = c := by
  rw [iterate_digitSum_mul_eq_iff b m a c hb hm ha hc]
  constructor
  · rintro ⟨i, j, h⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exfalso
      apply hba
      obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      have h' : a * b ^ i = (c * b ^ (d + 1)) * b ^ i := by rw [h]; ring
      have h'' := Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) i) h'
      exact ⟨c * b ^ d, by rw [h'']; ring⟩
    · exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) i) h
    · exfalso
      apply hbc
      obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
      have h' : (a * b ^ (d + 1)) * b ^ j = c * b ^ j := by rw [← h]; ring
      have h'' := Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) j) h'
      exact ⟨a * b ^ d, by rw [← h'']; ring⟩
  · rintro rfl
    exact ⟨0, 0, rfl⟩

end OAMD.DigitMul
