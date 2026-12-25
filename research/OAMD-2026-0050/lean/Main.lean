import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The best constant in an integral stability test with several delays

The equation is `x'(t) + ∑ j, a j t * x (h j t) = 0` with `n` terms, `a j ≥ 0` and `h j t ≤ t`,
normalised by `∑ j, a j t = 1`. The test bounds `∑ j, ∫ u in h j t..t, a j u` by a constant `M`.

* `best_constant`: for `n ≥ 4` the best constant is `1/(n-1)`.
* `no_for_two_or_more`: for every `n ≥ 2` some bound `M < 1` does not imply decay.
* `stable`, `unstable`: the two directions, for more general `n` and `M`.
* `class_nonempty`: the class of equations is not empty.

The exact constants for `n = 1, 2, 3` are not treated in this file.
-/

open MeasureTheory Set Finset intervalIntegral

namespace OAMD.DelayConstant

/-- `x` solves `x'(t) = -∑ j, a j t * x (h j t)` for `t ≥ t₀`, in integrated form. Before `t₀` the
function `x` is an arbitrary measurable history. -/
structure IsSolution {n : ℕ} (a h : Fin n → ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) : Prop where
  meas : Measurable x
  cont : ContinuousOn x (Ici t₀)
  eq : ∀ s t, t₀ ≤ s → s ≤ t → x t - x s = - ∫ u in s..t, ∑ j, a j u * x (h j u)

/-- The normalised equations: measurable coefficients `a j ≥ 0` with sum one, measurable delays
between `0` and `D`, and `∑ j, ∫ u in h j t..t, a j u ≤ M` for all `t`. -/
structure Admissible {n : ℕ} (M D : ℝ) (a h : Fin n → ℝ → ℝ) : Prop where
  meas_a : ∀ j, Measurable (a j)
  meas_h : ∀ j, Measurable (h j)
  nonneg : ∀ j t, 0 ≤ a j t
  sum_one : ∀ t, ∑ j, a j t = 1
  le : ∀ j t, h j t ≤ t
  bdd : ∀ j t, t - D ≤ h j t
  int : ∀ t, ∑ j, ∫ u in (h j t)..t, a j u ≤ M

lemma Admissible.le_one {n : ℕ} {M D : ℝ} {a h : Fin n → ℝ → ℝ} (H : Admissible M D a h) (j t) :
    a j t ≤ 1 := by
  rw [← H.sum_one t]
  exact Finset.single_le_sum (f := fun j => a j t) (fun i _ => H.nonneg i t) (Finset.mem_univ j)

lemma ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {s t C : ℝ} (hst : s ≤ t)
    (hC : ∀ u ∈ Icc s t, |f u| ≤ C) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hC u ⟨hu.1.le, hu.2⟩

lemma meas_floor {P : ℝ} (hP : 0 < P) : Measurable (fun t : ℝ => ((⌊t / P⌋ : ℤ) : ℝ)) := by
  apply Monotone.measurable
  intro s t hst
  have : s / P ≤ t / P := div_le_div_of_nonneg_right hst hP.le
  have h2 : ⌊s / P⌋ ≤ ⌊t / P⌋ := Int.floor_le_floor this
  show ((⌊s / P⌋ : ℤ) : ℝ) ≤ ((⌊t / P⌋ : ℤ) : ℝ)
  exact Int.cast_le.2 h2

/-- An integral over `[c, t]` of a coefficient that vanishes on `[c, d)`. -/
lemma int_tail {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) {c d t : ℝ} (hcd : c ≤ d)
    (hdt : d ≤ t) (h0 : ∀ u ∈ Ico c d, f u = 0) : ∫ u in c..t, f u ≤ t - d := by
  have i1 : ∀ s t, s ≤ t → IntervalIntegrable f volume s t := fun s t hst =>
    ii_of_bdd hf hst (fun u _ => hb u)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 c d hcd) (i1 d t hdt)]
  have e1 : ∫ u in c..d, f u = 0 := by
    have : ∫ u in c..d, f u = ∫ u in c..d, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ d := by
        simp [ae_iff, measure_singleton]
      filter_upwards [this] with u hud hu
      rw [uIoc_of_le hcd] at hu
      exact h0 u ⟨hu.1.le, lt_of_le_of_ne hu.2 hud⟩
    rw [this]; simp
  have e2 : ∫ u in d..t, f u ≤ ∫ u in d..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hdt (i1 d t hdt) (by simp)
      (fun u _ => (le_abs_self _).trans (hb u))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at e2
  rw [e1]; linarith

/-- The right-hand side is interval integrable along any locally bounded solution. -/
lemma rhs_ii {n : ℕ} {M D : ℝ} {a h : Fin n → ℝ → ℝ} (H : Admissible M D a h) {x : ℝ → ℝ}
    (hx : Measurable x) {s t C : ℝ} (hst : s ≤ t) (hC : ∀ u ∈ Icc (s - D) t, |x u| ≤ C) :
    IntervalIntegrable (fun u => ∑ j, a j u * x (h j u)) volume s t := by
  refine ii_of_bdd (C := C) ?_ hst ?_
  · exact Finset.measurable_sum _ fun j _ => (H.meas_a j).mul (hx.comp (H.meas_h j))
  · intro u hu
    calc |∑ j, a j u * x (h j u)| ≤ ∑ j, |a j u * x (h j u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, a j u * C := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (H.nonneg j u)]
        refine mul_le_mul_of_nonneg_left (hC _ ⟨?_, ?_⟩) (H.nonneg j u)
        · linarith [H.bdd j u, hu.1]
        · linarith [H.le j u, hu.2]
      _ = C := by rw [← Finset.sum_mul, H.sum_one, one_mul]

section glue
/-! ### A solution built from one cycle: each cycle is `-q` times the one before -/

noncomputable def kk (P t : ℝ) : ℤ := ⌊t / P⌋
noncomputable def st (P t : ℝ) : ℝ := t - kk P t * P
noncomputable def xg (P q : ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ := (-q) ^ (kk P t) * X (st P t)

variable {P q : ℝ} {X : ℝ → ℝ}

lemma kk_eq (hP : 0 < P) {k : ℤ} {t : ℝ} (h1 : k * P ≤ t) (h2 : t < (k + 1) * P) :
    kk P t = k := by
  unfold kk
  rw [Int.floor_eq_iff]
  exact ⟨by rwa [le_div_iff₀ hP], by rwa [div_lt_iff₀ hP]⟩

lemma kk_le (hP : 0 < P) (t : ℝ) : kk P t * P ≤ t := by
  have := Int.floor_le (t / P)
  rwa [le_div_iff₀ hP] at this

lemma lt_kk (hP : 0 < P) (t : ℝ) : t < (kk P t + 1) * P := by
  have := Int.lt_floor_add_one (t / P)
  rwa [div_lt_iff₀ hP] at this

lemma st_nonneg (hP : 0 < P) (t : ℝ) : 0 ≤ st P t := by
  have := kk_le hP t
  unfold st; linarith

lemma st_lt (hP : 0 < P) (t : ℝ) : st P t < P := by
  have := lt_kk hP t
  unfold st; linarith

lemma st_meas (hP : 0 < P) : Measurable (st P) :=
  measurable_id.sub ((meas_floor hP).mul_const _)

/-- Inside one cycle the counter is constant and the phase is a shift. -/
lemma phase (hP : 0 < P) (t : ℝ) {u : ℝ} (h1 : t - st P t ≤ u) (h2 : u ≤ t) :
    kk P u = kk P t ∧ st P u = u - (t - st P t) := by
  have e : t - st P t = kk P t * P := by unfold st; ring
  have hk : kk P u = kk P t := kk_eq hP (by linarith) (by linarith [lt_kk hP t])
  refine ⟨hk, ?_⟩
  rw [e]; unfold st; rw [hk]

lemma xg_in (hP : 0 < P) (t : ℝ) {u : ℝ} (h1 : t - st P t ≤ u) (h2 : u ≤ t) :
    xg P q X u = (-q) ^ kk P t * X (u - (t - st P t)) := by
  obtain ⟨h3, h4⟩ := phase hP t h1 h2
  rw [xg, h3, h4]

lemma xg_on (hP : 0 < P) (hq : 1 < q) (h0 : X 0 = 1) (h1 : X P = -q) (k : ℤ) {t : ℝ}
    (h2 : k * P ≤ t) (h3 : t ≤ (k + 1) * P) : xg P q X t = (-q) ^ k * X (t - k * P) := by
  rcases h3.lt_or_eq with h | h
  · simp only [xg, st, kk_eq hP h2 h]
  · have hk : kk P t = k + 1 := kk_eq hP (by push_cast; linarith) (by push_cast; linarith)
    have e1 : st P t = 0 := by unfold st; rw [hk, h]; push_cast; ring
    have e2 : t - k * P = P := by rw [h]; ring
    rw [xg, hk, e1, e2, h0, h1, zpow_add₀ (by linarith), zpow_one, mul_one]

lemma xg_cont (hP : 0 < P) (hq : 1 < q) (h0 : X 0 = 1) (h1 : X P = -q) (hX : Continuous X) :
    Continuous (xg P q X) := by
  have hg : ∀ k : ℤ, Continuous fun t => (-q) ^ k * X (t - k * P) := fun k =>
    continuous_const.mul (hX.comp (by fun_prop))
  rw [continuous_iff_continuousAt]
  intro u
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, k * P < u ∧ u ≤ (k + 1) * P := by
      refine ⟨⌈u / P⌉ - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one (u / P)
        push_cast
        rw [← lt_div_iff₀ hP]; linarith
      · have := Int.le_ceil (u / P)
        push_cast
        rw [← div_le_iff₀ hP]; linarith
    refine ((hg k).continuousWithinAt (s := Iic u) (x := u)).congr_of_eventuallyEq ?_
      (xg_on hP hq h0 h1 k hk1.le hk2)
    filter_upwards [Icc_mem_nhdsLE hk1] with v hv
    exact xg_on hP hq h0 h1 k hv.1 (hv.2.trans hk2)
  · have hk1 := kk_le hP u
    have hk2 := lt_kk hP u
    refine ((hg (kk P u)).continuousWithinAt (s := Ici u) (x := u)).congr_of_eventuallyEq ?_
      (xg_on hP hq h0 h1 _ hk1 hk2.le)
    filter_upwards [Icc_mem_nhdsGE hk2] with v hv
    exact xg_on hP hq h0 h1 _ (hk1.trans hv.1) hv.2

lemma xg_bdd (hP : 0 < P) (hq : 1 < q) (h0 : X 0 = 1) (hX : ∀ s, 0 ≤ s → s ≤ P → |X s| ≤ q)
    {t : ℝ} (ht : t ≤ 0) : |xg P q X t| ≤ 1 := by
  rcases ht.lt_or_eq with ht | rfl
  · have hk : kk P t ≤ -1 := by
      have : kk P t < 0 := by
        unfold kk; exact Int.floor_lt.2 (by simpa using div_neg_of_neg_of_pos ht hP)
      omega
    unfold xg
    rw [abs_mul, abs_zpow, abs_neg, abs_of_pos (by linarith : 0 < q)]
    calc q ^ kk P t * |X (st P t)| ≤ q ^ (-1 : ℤ) * q := by
          refine mul_le_mul (zpow_le_zpow_right₀ hq.le hk)
            (hX _ (st_nonneg hP t) (st_lt hP t).le) (abs_nonneg _) (by positivity)
      _ = 1 := by rw [zpow_neg_one]; exact inv_mul_cancel₀ (by linarith)
  · have : kk P 0 = 0 := kk_eq hP (by simp) (by simpa using hP)
    simp [xg, st, this, h0]

lemma xg_unbdd (hP : 0 < P) (hq : 1 < q) (h0 : X 0 = 1) (h1 : X P = -q) (C : ℝ) :
    ∃ t, 0 ≤ t ∧ C < |xg P q X t| := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hq
  refine ⟨k * P, by positivity, ?_⟩
  have := xg_on (t := k * P) hP hq h0 h1 (k : ℤ) (by simp) (by push_cast; nlinarith)
  rw [this]
  simp only [Int.cast_natCast, sub_self, h0, mul_one, zpow_natCast, abs_pow, abs_neg]
  rwa [abs_of_pos (by linarith : 0 < q)]

/-- If the cycle satisfies the equation away from countably many phases, so does the glued
function. -/
theorem xg_sol {n : ℕ} {M : ℝ} {a h : Fin n → ℝ → ℝ} (H : Admissible M P a h) (hP : 0 < P)
    (hq : 1 < q) (h0 : X 0 = 1) (h1 : X P = -q) (hX : Continuous X) {X' : ℝ → ℝ} {Z : Set ℝ}
    (hZ : Z.Countable) (hd : ∀ s ∈ Ioo 0 P, s ∉ Z → HasDerivAt X (X' s) s)
    (he : ∀ t, st P t ≠ 0 → st P t ∉ Z →
      (-q) ^ kk P t * X' (st P t) = -∑ j, a j t * xg P q X (h j t)) (t₀ : ℝ) :
    IsSolution a h t₀ (xg P q X) := by
  have hc := xg_cont hP hq h0 h1 hX
  refine ⟨hc.measurable, hc.continuousOn, ?_⟩
  intro s t _ hst
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s - P) (b := t)).exists_bound_of_continuousOn
    hc.continuousOn
  have hii := rhs_ii H hc.measurable hst (fun u hu => hC u hu)
  set S : Set ℝ := ⋃ k : ℤ, (fun z => (k : ℝ) * P + z) '' (insert 0 Z) with hS
  have hcount : S.Countable := Set.countable_iUnion fun k => (hZ.insert 0).image _
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (xg P q X)
    (fun u => -(∑ j, a j u * xg P q X (h j u))) hcount
    (a := s) (b := t) hc.continuousOn (fun u hu => ?_) hii.neg
  · rw [intervalIntegral.integral_neg] at this
    linarith
  · have hmem : ∀ z ∈ insert 0 Z, st P u ≠ z := by
      intro z hz hzu
      refine hu.2 (Set.mem_iUnion.2 ⟨kk P u, z, hz, ?_⟩)
      rw [← hzu]; unfold st; ring
    have z1 : st P u ≠ 0 := hmem 0 (Set.mem_insert _ _)
    have z2 : st P u ∉ Z := fun hz => hmem _ (Set.mem_insert_of_mem _ hz) rfl
    have hpos : 0 < st P u := lt_of_le_of_ne (st_nonneg hP u) (Ne.symm z1)
    rw [← he u z1 z2]
    have d : HasDerivAt (fun v => (-q) ^ kk P u * X (v - kk P u * P))
        ((-q) ^ kk P u * X' (st P u)) u := by
      have d1 := hd _ ⟨hpos, st_lt hP u⟩ z2
      exact (HasDerivAt.comp_sub_const u (kk P u * P) d1).const_mul _
    refine d.congr_of_eventuallyEq ?_
    have l1 : kk P u * P < u := by unfold st at hpos; linarith
    filter_upwards [Ioo_mem_nhds l1 (lt_kk hP u)] with v hv
    exact xg_on hP hq h0 h1 _ hv.1.le hv.2.le

end glue

section unstable
variable (N : ℕ) (M S : ℝ)

noncomputable def per : ℝ := S + N * M
noncomputable def X (s : ℝ) : ℝ := if s ≤ S then Real.exp (-s) else Real.exp (-S) - (s - S)
noncomputable def qq : ℝ := N * M - Real.exp (-S)
def act (j : ℕ) (t : ℝ) : Prop := S + j * M ≤ st (per N M S) t ∧ st (per N M S) t < S + (j + 1) * M

open Classical in
noncomputable def aa : Fin (N + 1) → ℝ → ℝ :=
  Fin.cons (fun t => if st (per N M S) t < S then 1 else 0)
    (fun (j : Fin N) t => if act N M S j t then 1 else 0)

open Classical in
noncomputable def hh : Fin (N + 1) → ℝ → ℝ :=
  Fin.cons (fun t => t) (fun (j : Fin N) t => if act N M S j t then t - st (per N M S) t else t)

variable {N M S}

lemma X_cont : Continuous (X S) := by
  unfold X
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · fun_prop
  · fun_prop
  · intro x hx
    have hx' : x = S := hx
    simp [hx']

lemma X_zero (hS : 0 < S) : X S 0 = 1 := by simp [X, hS.le]

lemma X_per (hN : 0 < N * M) : X S (per N M S) = - qq N M S := by
  have : ¬ (S + N * M ≤ S) := by linarith
  simp only [X, per, qq, this, ite_false]; ring

lemma act_unique (hM : 0 < M) {i j : ℕ} {t : ℝ} (hi : act N M S i t) (hj : act N M S j t) :
    i = j := by
  have h1 : (i : ℝ) * M < (j + 1) * M := by linarith [hi.1, hj.2]
  have h2 : (j : ℝ) * M < (i + 1) * M := by linarith [hj.1, hi.2]
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h1 hM.le
  have h4 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right h2 hM.le
  have h5 : i < j + 1 := by exact_mod_cast h3
  have h6 : j < i + 1 := by exact_mod_cast h4
  omega

lemma act_exists (hM : 0 < M) (hP : 0 < per N M S) {t : ℝ} (h : S ≤ st (per N M S) t) :
    ∃ j : Fin N, act N M S j t := by
  have h2 := st_lt hP t
  have h0 : 0 ≤ (st (per N M S) t - S) / M := div_nonneg (by linarith) hM.le
  have h3 : (st (per N M S) t - S) / M < N := by
    have e : per N M S = S + N * M := rfl
    rw [div_lt_iff₀ hM]; linarith
  have h4 : ⌊(st (per N M S) t - S) / M⌋₊ < N := (Nat.floor_lt h0).2 h3
  refine ⟨⟨_, h4⟩, ?_, ?_⟩
  · have := Nat.floor_le h0
    rw [le_div_iff₀ hM] at this
    simp only; linarith
  · have := Nat.lt_floor_add_one ((st (per N M S) t - S) / M)
    rw [div_lt_iff₀ hM] at this
    simp only; linarith

lemma not_act (hM : 0 < M) {t : ℝ} (h : st (per N M S) t < S) (j : ℕ) : ¬ act N M S j t := by
  rintro ⟨h1, _⟩
  have : 0 ≤ (j : ℝ) * M := by positivity
  linarith

/-- Sum over all terms: a value attached to the active term only. -/
lemma sum_active (hM : 0 < M) (hP : 0 < per N M S) (t : ℝ) (f : Fin (N + 1) → ℝ)
    (h0 : ¬ st (per N M S) t < S → f 0 = 0) (hj : ∀ j : Fin N, ¬ act N M S j t → f j.succ = 0) :
    (st (per N M S) t < S ∧ ∑ j, f j = f 0) ∨
      ∃ j : Fin N, S ≤ st (per N M S) t ∧ act N M S j t ∧ ∑ i, f i = f j.succ := by
  rw [Fin.sum_univ_succ]
  by_cases h : st (per N M S) t < S
  · left
    refine ⟨h, ?_⟩
    rw [Finset.sum_eq_zero (fun j _ => hj j (not_act hM h j)), add_zero]
  · right
    obtain ⟨j, hj1⟩ := act_exists hM hP (not_lt.1 h)
    refine ⟨j, not_lt.1 h, hj1, ?_⟩
    rw [h0 h, zero_add]
    refine Finset.sum_eq_single j (fun i _ hij => hj i fun hi => hij ?_) (by simp)
    exact Fin.ext (act_unique hM hi hj1)

lemma act_meas (hP : 0 < per N M S) (j : ℕ) : MeasurableSet {t | act N M S j t} :=
  (measurableSet_le measurable_const (st_meas hP)).inter
    (measurableSet_lt (st_meas hP) measurable_const)

lemma aa_int (hM : 0 < M) (hS : 0 < S) (hP : 0 < per N M S) (j : Fin N) {t : ℝ}
    (ht : act N M S j t) : ∫ u in (t - st (per N M S) t)..t, aa N M S j.succ u ≤ M := by
  classical
  set c := t - st (per N M S) t with hc
  set d := c + (S + j * M) with hd
  have hj0 : 0 ≤ (j : ℝ) * M := by positivity
  have hcd : c ≤ d := by linarith
  have hdt : d ≤ t := by linarith [ht.1]
  have hmeas : Measurable (aa N M S j.succ) := by
    simp only [aa, Fin.cons_succ]
    exact Measurable.ite (act_meas hP j) measurable_const measurable_const
  have hb : ∀ u, |aa N M S j.succ u| ≤ 1 := by
    intro u; simp only [aa, Fin.cons_succ]; split_ifs <;> simp
  refine (int_tail hmeas hb hcd hdt fun u hu => ?_).trans (by linarith [ht.2])
  have hp := (phase hP t hu.1 (hu.2.le.trans hdt)).2
  have : ¬ act N M S j u := by
    rintro ⟨h1, _⟩
    rw [hp] at h1
    linarith [hu.2]
  simp [aa, Fin.cons_succ, this]

theorem aa_admissible (hM : 0 < M) (hS : 0 < S) :
    Admissible M (per N M S) (aa N M S) (hh N M S) := by
  classical
  have hP : 0 < per N M S := by
    have : 0 ≤ (N : ℝ) * M := by positivity
    unfold per; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [aa, Fin.cons_zero]
      exact Measurable.ite (measurableSet_lt (st_meas hP) measurable_const) measurable_const
        measurable_const
    · simp only [aa, Fin.cons_succ]
      exact Measurable.ite (act_meas hP j) measurable_const measurable_const
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [hh, Fin.cons_zero]; exact measurable_id
    · simp only [hh, Fin.cons_succ]
      exact Measurable.ite (act_meas hP j) (measurable_id.sub (st_meas hP)) measurable_id
  · intro j t
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [aa, Fin.cons_zero]; split_ifs <;> norm_num
    · simp only [aa, Fin.cons_succ]; split_ifs <;> norm_num
  · intro t
    rcases sum_active hM hP t (fun j => aa N M S j t) (fun h => by simp [aa, h])
      (fun j h => by simp [aa, h]) with ⟨h, e⟩ | ⟨j, h, hj, e⟩
    · rw [e]; simp [aa, h]
    · rw [e]; simp [aa, hj]
  · intro j t
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hh]
    · simp only [hh, Fin.cons_succ]; split_ifs
      · linarith [st_nonneg hP t]
      · exact le_rfl
  · intro j t
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [hh, Fin.cons_zero]; linarith
    · simp only [hh, Fin.cons_succ]; split_ifs
      · linarith [st_lt hP t]
      · linarith
  · intro t
    rcases sum_active hM hP t (fun j => ∫ u in (hh N M S j t)..t, aa N M S j u)
      (fun h => by simp [hh]) (fun j h => by simp [hh, h]) with ⟨h, e⟩ | ⟨j, h, hj, e⟩
    · rw [e]; simp [hh, hM.le]
    · rw [e]; simp only [hh, Fin.cons_succ, hj, ite_true]
      exact aa_int hM hS hP j hj

/-- The slope of the cycle. -/
noncomputable def X' (S s : ℝ) : ℝ := if s < S then -Real.exp (-s) else -1

lemma X_deriv {s : ℝ} (hs : s ∉ ({S} : Set ℝ)) : HasDerivAt (X S) (X' S s) s := by
  rcases lt_or_gt_of_ne (show s ≠ S from hs) with h | h
  · rw [X', ite_eq_left h]
    have d : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
      ((hasDerivAt_id' s).fun_neg).exp
    have d2 := d.congr_of_eventuallyEq (f₁ := X S) (by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact ite_eq_left (le_of_lt hu))
    convert d2 using 1; ring
  · rw [X', ite_eq_right (not_lt.2 h.le)]
    have d : HasDerivAt (fun u : ℝ => Real.exp (-S) - (u - S)) (-1) s :=
      ((hasDerivAt_id' s).sub_const S).const_sub _
    exact d.congr_of_eventuallyEq (f₁ := X S) (by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact ite_eq_right (not_le.2 hu))

lemma rhs_val (hM : 0 < M) (hS : 0 < S) (hP : 0 < per N M S) (q t : ℝ) :
    (-q) ^ kk (per N M S) t * X' S (st (per N M S) t) =
      -∑ j, aa N M S j t * xg (per N M S) q (X S) (hh N M S j t) := by
  classical
  have h0 := st_nonneg hP t
  rcases sum_active hM hP t (fun j => aa N M S j t * xg (per N M S) q (X S) (hh N M S j t))
      (fun h => by simp [aa, h]) (fun j h => by simp [aa, h]) with ⟨h, e⟩ | ⟨j, h, hj, e⟩
  · rw [e]; simp [aa, hh, h, xg, X', X, h.le]
  · rw [e]
    simp only [aa, hh, Fin.cons_succ, hj, ite_true, one_mul]
    rw [xg_in hP t le_rfl (by linarith), sub_self, X_zero hS, X', ite_eq_right (not_lt.2 h)]
    ring

end unstable

/-- For `N+1` terms and `N*M > 1` there is an equation with an unbounded solution. -/
theorem unstable (N : ℕ) (M : ℝ) (hM : 0 < M) (h : 1 < N * M) :
    ∃ (D : ℝ) (a h : Fin (N + 1) → ℝ → ℝ) (x : ℝ → ℝ), Admissible M D a h ∧
      IsSolution a h 0 x ∧ Continuous x ∧ (∀ t ≤ 0, |x t| ≤ 1) ∧ ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  set ε : ℝ := (N * M - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set S : ℝ := 1 / ε with hSd
  have hS : 0 < S := by positivity
  have hexp : Real.exp (-S) < ε := by
    have h1 : S + 1 ≤ Real.exp S := Real.add_one_le_exp S
    rw [Real.exp_neg]
    have h2 : (Real.exp S)⁻¹ < S⁻¹ := inv_strictAnti₀ hS (by linarith)
    have h3 : S⁻¹ = ε := by rw [hSd]; simp
    linarith
  have hN : 0 < N * M := by linarith
  have hq : 1 < qq N M S := by unfold qq; linarith
  have hP : 0 < per N M S := by unfold per; linarith
  have H := aa_admissible (N := N) hM hS
  refine ⟨_, _, _, xg (per N M S) (qq N M S) (X S), H,
    xg_sol H hP hq (X_zero hS) (X_per hN) X_cont (Set.countable_singleton S)
      (fun s _ hs => X_deriv hs) (fun t _ _ => rhs_val hM hS hP _ t) 0,
    xg_cont hP hq (X_zero hS) (X_per hN) X_cont, fun t ht => xg_bdd hP hq (X_zero hS) ?_ ht,
    xg_unbdd hP hq (X_zero hS) (X_per hN)⟩
  intro s h1 h2
  rw [abs_le]
  unfold X
  have e0 := Real.exp_pos (-S)
  split_ifs with hs
  · have := Real.exp_pos (-s)
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    constructor <;> linarith
  · have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold per at h2
    unfold qq at *
    constructor <;> linarith

section fubini

lemma swapII {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ s u, |F s u| ≤ C) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ s in c..d, ∫ u in a..b, F s u = ∫ u in a..b, ∫ s in c..d, F s u := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  exact Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => hC _ _)

lemma ii1 {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ s, |f s| ≤ 1) (s t : ℝ) :
    IntervalIntegrable f volume s t := by
  rcases le_total s t with h | h
  · exact ii_of_bdd hf h (fun u _ => h1 u)
  · exact (ii_of_bdd hf h (fun u _ => h1 u)).symm

lemma cut_right {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ s, |f s| ≤ 1) {c s d : ℝ}
    (hcs : c ≤ s) (hsd : s ≤ d) :
    ∫ u in c..d, (if s < u then f u else 0) = ∫ u in s..d, f u := by
  have hm : Measurable fun u => if s < u then f u else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) hf measurable_const
  have hb : ∀ u, |if s < u then f u else 0| ≤ 1 := by
    intro u; split_ifs
    · exact h1 u
    · simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii1 hm hb c s) (ii1 hm hb s d)]
  have e1 : ∫ u in c..s, (if s < u then f u else 0) = ∫ u in c..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hcs] at hu
    simp [not_lt.2 hu.2]
  have e2 : ∫ u in s..d, (if s < u then f u else 0) = ∫ u in s..d, f u := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hsd] at hu
    simp [hu.1]
  rw [e1, e2]; simp

lemma cut_left {f : ℝ → ℝ} (hf : Measurable f) (h1 : ∀ s, |f s| ≤ 1) {c u d : ℝ}
    (hcu : c ≤ u) (hud : u ≤ d) :
    ∫ s in c..d, (if s < u then f s else 0) = ∫ s in c..u, f s := by
  have hm : Measurable fun s => if s < u then f s else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) hf measurable_const
  have hb : ∀ s, |if s < u then f s else 0| ≤ 1 := by
    intro s; split_ifs
    · exact h1 s
    · simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii1 hm hb c u) (ii1 hm hb u d)]
  have e1 : ∫ s in c..u, (if s < u then f s else 0) = ∫ s in c..u, f s := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u := by simp [ae_iff, measure_singleton]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hs hs2
    rw [uIoc_of_le hcu] at hs2
    simp [lt_of_le_of_ne hs2.2 hs]
  have e2 : ∫ s in u..d, (if s < u then f s else 0) = ∫ s in u..d, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hud] at hs
    simp [not_lt.2 hs.1]
  rw [e1, e2]; simp

/-- Layer cake along an interval. -/
lemma layer {w v : ℝ → ℝ} (hw : Measurable w) (hw1 : ∀ s, |w s| ≤ 1) (hv : Measurable v)
    (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1) {c d : ℝ} (hcd : c ≤ d) :
    ∫ s in c..d, w s * v s =
      ∫ η in (0:ℝ)..1, ∫ s in c..d, w s * (if η < v s then 1 else 0) := by
  have key : ∀ s, w s * v s = ∫ η in (0:ℝ)..1, w s * (if η < v s then 1 else 0) := by
    intro s
    rw [intervalIntegral.integral_const_mul,
      cut_left (f := fun _ => 1) measurable_const (by simp) (hv0 s) (hv1 s)]
    simp
  simp_rw [key]
  refine swapII (C := 1) ?_ ?_ zero_le_one hcd
  · refine (hw.comp measurable_fst).mul (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_lt measurable_snd (hv.comp measurable_fst)
  · intro s η
    split_ifs <;> simp [hw1 s]

end fubini

section weight

/-- The exponential weight, capped at one. -/
noncomputable def gg (T s : ℝ) : ℝ := min 1 (Real.exp (-(Real.exp 1 * (T - s))))

lemma gg_meas (T : ℝ) : Measurable (gg T) := by
  unfold gg; fun_prop

lemma gg_nonneg (T s : ℝ) : 0 ≤ gg T s := le_min zero_le_one (Real.exp_pos _).le
lemma gg_le_one (T s : ℝ) : gg T s ≤ 1 := min_le_left _ _
lemma gg_abs (T s : ℝ) : |gg T s| ≤ 1 := by
  rw [abs_of_nonneg (gg_nonneg T s)]; exact gg_le_one T s

lemma gg_of_ge {T s : ℝ} (h : T ≤ s) : gg T s = 1 := by
  unfold gg
  refine min_eq_left (Real.one_le_exp ?_)
  have := Real.exp_pos 1
  nlinarith

lemma gg_of_le {T s : ℝ} (h : s ≤ T) : gg T s = Real.exp (-(Real.exp 1 * (T - s))) := by
  unfold gg
  refine min_eq_right (Real.exp_le_one_iff.2 ?_)
  have := Real.exp_pos 1
  nlinarith

lemma gg_int {T c d : ℝ} (hcd : c ≤ d) (hd : d ≤ T) :
    Real.exp 1 * ∫ s in c..d, gg T s = gg T d - gg T c := by
  rw [← intervalIntegral.integral_const_mul]
  have e : ∫ s in c..d, Real.exp 1 * gg T s =
      ∫ s in c..d, Real.exp (-(Real.exp 1 * (T - s))) * Real.exp 1 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hcd] at hs
    rw [gg_of_le (hs.2.trans hd), mul_comm]
  rw [e, gg_of_le hd, gg_of_le (hcd.trans hd)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp (-(Real.exp 1 * (T - s)))) (fun s _ => ?_) ?_
  · have h0 : HasDerivAt (fun s : ℝ => -(Real.exp 1 * (T - s))) (Real.exp 1) s := by
      have := (((hasDerivAt_id' s).const_sub T).const_mul (Real.exp 1)).fun_neg
      convert this using 1; ring
    exact h0.exp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The inequality at one level. -/
lemma level_ineq {M T t₁ τ : ℝ} (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1) (h1 : t₁ ≤ τ)
    (h2 : τ ≤ T) :
    (∫ s in t₁..τ, gg T s) - (∫ s in τ..(min (τ + M) T), (1 - gg T s)) - gg T τ + gg T t₁
      ≤ -M + gg T t₁ := by
  set E := Real.exp 1 with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 one_pos
  have hE0 : 0 < E := by linarith
  set c := min (τ + M) T with hc
  have hτc : τ ≤ c := le_min (by linarith) h2
  have hcT : c ≤ T := min_le_right _ _
  have i1 := gg_int h1 h2
  have i2 := gg_int hτc hcT
  rw [← hE] at i1 i2
  rw [intervalIntegral.integral_sub (by simp) (ii1 (gg_meas T) (gg_abs T) _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have g0 := gg_nonneg T t₁
  have gτ : gg T τ = Real.exp (-(E * (T - τ))) := gg_of_le h2
  suffices hs : E * ((∫ s in t₁..τ, gg T s) - ((c - τ) - ∫ s in τ..c, gg T s) - gg T τ + M) ≤ 0 by
    have := nonpos_of_mul_nonpos_right hs hE0
    linarith
  have e : E * ((∫ s in t₁..τ, gg T s) - ((c - τ) - ∫ s in τ..c, gg T s) - gg T τ + M) =
      gg T c - gg T t₁ - E * gg T τ + E * (M - (c - τ)) := by
    linear_combination i1 + i2
  rw [e]
  rcases le_total (τ + M) T with h | h
  · have hc' : c = τ + M := min_eq_left h
    have : gg T c ≤ E * gg T τ := by
      rw [hc', gg_of_le h, gτ, hE, ← Real.exp_add, ← hE]
      apply Real.exp_le_exp.2
      nlinarith
    rw [hc'] at this ⊢
    have e2 : M - (τ + M - τ) = 0 := by ring
    rw [e2]; linarith
  · have hc' : c = T := min_eq_right h
    rw [hc', gg_of_ge le_rfl, gτ]
    have k1 : 1 + E * (M - (T - τ)) ≤ Real.exp (E * (M - (T - τ))) := by
      linarith [Real.add_one_le_exp (E * (M - (T - τ)))]
    have k2 : Real.exp (E * (M - (T - τ))) ≤ E * Real.exp (-(E * (T - τ))) := by
      nth_rewrite 2 [hE]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    linarith

end weight

section contraction

lemma mlo {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by nlinarith

/-- One term: its total weighted activity seen from a level. -/
lemma one_term {α b : ℝ → ℝ} (hα : Measurable α) (hα0 : ∀ s, 0 ≤ α s) (hα1 : ∀ s, α s ≤ 1)
    (hb : Measurable b) (hb0 : ∀ s, 0 ≤ b s) (hb1 : ∀ s, b s ≤ 1) {M T t₁ τ ξ : ℝ}
    (hM : 0 ≤ M) (h1 : t₁ ≤ τ) (h2 : τ ≤ T) (h3 : T ≤ ξ)
    (hbs : ∀ s ∈ Icc τ ξ, b s ≠ 0 → ∫ u in τ..s, α u ≤ M) :
    ∫ s in t₁..ξ, gg T s * α s * b s ≤
      (∫ s in t₁..τ, gg T s * α s) + M - ∫ s in τ..(min (τ + M) T), (1 - gg T s) * α s := by
  have hαa : ∀ s, |α s| ≤ 1 := fun s => by rw [abs_of_nonneg (hα0 s)]; exact hα1 s
  have iα := ii1 hα hαa
  have hg := gg_meas T
  have g0 := gg_nonneg T
  have g1 := gg_le_one T
  have p1 : ∀ s, 0 ≤ gg T s * α s := fun s => mul_nonneg (g0 s) (hα0 s)
  have p1' : ∀ s, gg T s * α s ≤ 1 := fun s => mlo (g1 s) (hα0 s) (hα1 s)
  have p2 : ∀ s, 0 ≤ (1 - gg T s) * α s := fun s => mul_nonneg (by linarith [g1 s]) (hα0 s)
  have p2' : ∀ s, (1 - gg T s) * α s ≤ 1 := fun s =>
    mlo (by linarith [g0 s]) (hα0 s) (hα1 s)
  have p3 : ∀ s, 0 ≤ gg T s * α s * b s := fun s => mul_nonneg (p1 s) (hb0 s)
  have p3' : ∀ s, gg T s * α s * b s ≤ gg T s * α s := fun s =>
    mul_le_of_le_one_right (p1 s) (hb1 s)
  have i1 := ii1 (hg.mul hα) (fun s => by
    simp only [Pi.mul_apply]; rw [abs_of_nonneg (p1 s)]; exact p1' s)
  have i2 : ∀ s t, IntervalIntegrable (fun s => (1 - gg T s) * α s) volume s t :=
    ii1 ((measurable_const.sub hg).mul hα) (fun s => by
      rw [abs_of_nonneg (p2 s)]; exact p2' s)
  have i3 : ∀ s t, IntervalIntegrable (fun s => gg T s * α s * b s) volume s t :=
    ii1 ((hg.mul hα).mul hb) (fun s => by
      rw [abs_of_nonneg (p3 s)]; exact (p3' s).trans (p1' s))
  have i1' : ∀ s t, IntervalIntegrable (fun s => gg T s * α s) volume s t := i1
  set c := min (τ + M) T with hc
  have hτc : τ ≤ c := le_min (by linarith) h2
  have hcT : c ≤ T := min_le_right _ _
  have hcont : Continuous fun s => ∫ u in τ..s, α u :=
    intervalIntegral.continuous_primitive iα τ
  set K := Icc τ ξ ∩ {s | ∫ u in τ..s, α u ≤ M} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have hcK : c ∈ K := by
    refine ⟨⟨hτc, hcT.trans h3⟩, ?_⟩
    have : ∫ u in τ..c, α u ≤ ∫ u in τ..c, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hτc (iα _ _) (by simp) (fun u _ => hα1 u)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    have h4 : c ≤ τ + M := min_le_left _ _
    simp only [mem_ofPred_eq]; linarith
  set σ := sSup K with hσ
  have hσK : σ ∈ K := hKc.sSup_mem ⟨c, hcK⟩
  have hcσ : c ≤ σ := le_csSup hKc.bddAbove hcK
  have hσM : ∫ u in τ..σ, α u ≤ M := hσK.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (i3 t₁ τ) (i3 τ ξ),
    ← intervalIntegral.integral_add_adjacent_intervals (i3 τ σ) (i3 σ ξ)]
  have e3 : ∫ s in σ..ξ, gg T s * α s * b s = 0 := by
    have : ∫ s in σ..ξ, gg T s * α s * b s = ∫ s in σ..ξ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le hσK.1.2] at hs
      have : b s = 0 := by
        by_contra hne
        have hs2 : s ∈ Icc τ ξ := ⟨hσK.1.1.trans hs.1.le, hs.2⟩
        have : s ≤ σ := le_csSup hKc.bddAbove ⟨hs2, hbs s hs2 hne⟩
        linarith [hs.1]
      simp [this]
    rw [this]; simp
  have e1 : ∫ s in t₁..τ, gg T s * α s * b s ≤ ∫ s in t₁..τ, gg T s * α s :=
    intervalIntegral.integral_mono_on h1 (i3 _ _) (i1' _ _) (fun s _ => p3' s)
  have e2 : ∫ s in τ..σ, gg T s * α s * b s ≤ ∫ s in τ..σ, gg T s * α s :=
    intervalIntegral.integral_mono_on hσK.1.1 (i3 _ _) (i1' _ _) (fun s _ => p3' s)
  have e4 : ∫ s in τ..σ, gg T s * α s =
      (∫ s in τ..σ, α s) - ∫ s in τ..σ, (1 - gg T s) * α s := by
    rw [← intervalIntegral.integral_sub (iα _ _) (i2 _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have e5 : ∫ s in τ..σ, (1 - gg T s) * α s =
      (∫ s in τ..c, (1 - gg T s) * α s) + ∫ s in c..σ, (1 - gg T s) * α s :=
    (intervalIntegral.integral_add_adjacent_intervals (i2 _ _) (i2 _ _)).symm
  have e6 : 0 ≤ ∫ s in c..σ, (1 - gg T s) * α s :=
    intervalIntegral.integral_nonneg hcσ (fun s _ => p2 s)
  linarith

variable {n : ℕ} {M D : ℝ} {a h : Fin n → ℝ → ℝ}

lemma sum_term (H : Admissible M D a h) (f : ℝ → ℝ) (s : ℝ) : ∑ j, f s * a j s = f s := by
  rw [← Finset.mul_sum, H.sum_one, mul_one]

/-- All terms at one level. -/
lemma all_terms (H : Admissible M D a h) (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1)
    {b : Fin n → ℝ → ℝ} (hb : ∀ j, Measurable (b j)) (hb0 : ∀ j s, 0 ≤ b j s)
    (hb1 : ∀ j s, b j s ≤ 1) {T t₁ τ ξ : ℝ} (h1 : t₁ ≤ τ) (h2 : τ ≤ T) (h3 : T ≤ ξ)
    (hbs : ∀ j, ∀ s ∈ Icc τ ξ, b j s ≠ 0 → ∫ u in τ..s, a j u ≤ M) :
    ∑ j, ∫ s in t₁..ξ, gg T s * a j s * b j s ≤ (n - 1) * M + gg T τ := by
  have hg := gg_meas T
  have i1 : ∀ j s t, IntervalIntegrable (fun s => gg T s * a j s) volume s t := fun j =>
    ii1 (hg.mul (H.meas_a j)) (fun s => by
      rw [abs_of_nonneg (mul_nonneg (gg_nonneg T s) (H.nonneg j s))]
      exact mlo (gg_le_one T s) (H.nonneg j s) (H.le_one j s))
  have i2 : ∀ j s t, IntervalIntegrable (fun s => (1 - gg T s) * a j s) volume s t := fun j =>
    ii1 ((measurable_const.sub hg).mul (H.meas_a j)) (fun s => by
      rw [abs_of_nonneg (mul_nonneg (by linarith [gg_le_one T s]) (H.nonneg j s))]
      exact mlo (by linarith [gg_nonneg T s]) (H.nonneg j s) (H.le_one j s))
  have k1 : ∑ j, ∫ s in t₁..τ, gg T s * a j s = ∫ s in t₁..τ, gg T s := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => i1 j _ _)]
    exact intervalIntegral.integral_congr fun s _ => sum_term H (gg T) s
  have k2 : ∑ j, ∫ s in τ..(min (τ + M) T), (1 - gg T s) * a j s =
      ∫ s in τ..(min (τ + M) T), (1 - gg T s) := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => i2 j _ _)]
    exact intervalIntegral.integral_congr fun s _ => sum_term H (fun s => 1 - gg T s) s
  have k3 : ∑ j, ∫ s in t₁..ξ, gg T s * a j s * b j s ≤
      ∑ j, ((∫ s in t₁..τ, gg T s * a j s) + M -
        ∫ s in τ..(min (τ + M) T), (1 - gg T s) * a j s) :=
    Finset.sum_le_sum fun j _ => one_term (H.meas_a j) (H.nonneg j) (H.le_one j) (hb j)
      (hb0 j) (hb1 j) hM h1 h2 h3 (hbs j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, k1, k2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k3
  have := level_ineq (T := T) hM hM1 h1 h2
  linarith

/-- **Key estimate.** After a zero `T`, the solution falls by at most
`(n-1) M + exp (-e (T - t₁))` if it was at most one on `[t₁ - D, T]`. -/
theorem key (H : Admissible M D a h) (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1) {x : ℝ → ℝ}
    {t₀ t₁ T ξ C : ℝ} (hx : IsSolution a h t₀ x) (h01 : t₀ ≤ t₁) (h1 : t₁ ≤ T) (h2 : T ≤ ξ)
    (hC : ∀ u ∈ Icc (t₁ - D) ξ, |x u| ≤ C) (hx1 : ∀ u ∈ Icc (t₁ - D) T, x u ≤ 1)
    (hT : x T = 0) (hneg : ∀ u ∈ Icc T ξ, x u ≤ 0) :
    -x ξ ≤ (n - 1) * M + gg T t₁ := by
  classical
  have hD : 0 ≤ D := by
    by_contra hD
    have hn : n = 0 := by
      by_contra hn
      have j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      linarith [H.bdd j 0, H.le j 0]
    subst hn
    have := H.sum_one 0
    simp at this
  -- the running maximum
  set y : ℝ → ℝ := fun u => if u < t₁ then 1 else if u < T then sSup (x '' Icc u T) else 0 with hy
  have im : ∀ {u}, t₁ ≤ u → ∀ v ∈ x '' Icc u T, v ≤ 1 := by
    rintro u hu _ ⟨w, hw, rfl⟩
    exact hx1 w ⟨by linarith [hw.1], hw.2⟩
  have y_mid : ∀ {u}, t₁ ≤ u → u < T → y u = sSup (x '' Icc u T) := by
    intro u h3 h4; simp only [hy, not_lt.2 h3, h4, ite_false, ite_true]
  have y_end : ∀ {u}, T ≤ u → y u = 0 := by
    intro u h3; simp only [hy, not_lt.2 (h1.trans h3), not_lt.2 h3, ite_false]
  have y_start : ∀ {u}, u < t₁ → y u = 1 := by
    intro u h3; simp only [hy, h3, ite_true]
  have y0 : ∀ u, 0 ≤ y u := by
    intro u
    rcases lt_or_ge u t₁ with h3 | h3
    · rw [y_start h3]; exact zero_le_one
    rcases lt_or_ge u T with h4 | h4
    · rw [y_mid h3 h4, ← hT]
      exact le_csSup ⟨1, fun v hv => im h3 v hv⟩ ⟨T, ⟨h4.le, le_rfl⟩, rfl⟩
    · rw [y_end h4]
  have y1 : ∀ u, y u ≤ 1 := by
    intro u
    rcases lt_or_ge u t₁ with h3 | h3
    · rw [y_start h3]
    rcases lt_or_ge u T with h4 | h4
    · rw [y_mid h3 h4]
      exact csSup_le ⟨x T, T, ⟨h4.le, le_rfl⟩, rfl⟩ (im h3)
    · rw [y_end h4]; exact zero_le_one
  have yanti : Antitone y := by
    intro u v huv
    rcases lt_or_ge u t₁ with h3 | h3
    · rw [y_start h3]; exact y1 v
    rcases lt_or_ge v T with h4 | h4
    · rw [y_mid h3 (huv.trans_lt h4), y_mid (h3.trans huv) h4]
      exact csSup_le_csSup ⟨1, fun w hw => im h3 w hw⟩ ⟨x T, T, ⟨h4.le, le_rfl⟩, rfl⟩
        (Set.image_mono (Icc_subset_Icc_left huv))
    · rw [y_end h4]; exact y0 u
  have ymeas : Measurable y := yanti.measurable
  have xley : ∀ u ∈ Icc (t₁ - D) ξ, x u ≤ y u := by
    intro u hu
    rcases lt_or_ge u t₁ with h3 | h3
    · rw [y_start h3]; exact hx1 u ⟨hu.1, by linarith⟩
    rcases lt_or_ge u T with h4 | h4
    · rw [y_mid h3 h4]
      exact le_csSup ⟨1, fun w hw => im h3 w hw⟩ ⟨u, ⟨le_rfl, h4.le⟩, rfl⟩
    · rw [y_end h4]; exact hneg u ⟨h4, hu.2⟩
  -- the majorant of the right-hand side
  set z : ℝ → ℝ := fun s => ∑ j, a j s * y (h j s) with hz
  have zmeas : Measurable z :=
    Finset.measurable_sum _ fun j _ => (H.meas_a j).mul (ymeas.comp (H.meas_h j))
  have z0 : ∀ s, 0 ≤ z s := fun s => Finset.sum_nonneg fun j _ => mul_nonneg (H.nonneg j s) (y0 _)
  have z1 : ∀ s, z s ≤ 1 := by
    intro s
    rw [← H.sum_one s]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (H.nonneg j s) (y1 _)
  have zabs : ∀ s, |z s| ≤ 1 := fun s => by rw [abs_of_nonneg (z0 s)]; exact z1 s
  have iz := ii1 zmeas zabs
  have rhsz : ∀ s ∈ Icc t₁ ξ, ∑ j, a j s * x (h j s) ≤ z s := by
    intro s hs
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (xley _ ⟨?_, ?_⟩) (H.nonneg j s)
    · linarith [H.bdd j s, hs.1]
    · linarith [H.le j s, hs.2]
  have fall : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ ξ → x s - x t ≤ ∫ u in s..t, z u := by
    intro s t hs hst ht
    have e := hx.eq s t (h01.trans hs) hst
    have i := rhs_ii H hx.meas hst (C := C)
      (fun u hu => hC u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have := intervalIntegral.integral_mono_on hst i (iz s t)
      (fun u hu => rhsz u ⟨hs.trans hu.1, hu.2.trans ht⟩)
    linarith
  -- Step 1
  have step0 : ∀ u ∈ Icc t₁ T, y u ≤ ∫ s in u..T, z s := by
    intro u hu
    rcases hu.2.lt_or_eq with h4 | h4
    · rw [y_mid hu.1 h4]
      refine csSup_le ⟨x T, T, ⟨h4.le, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      have k1 := fall v T (hu.1.trans hv.1) hv.2 h2
      have k2 := intervalIntegral.integral_add_adjacent_intervals (iz u v) (iz v T)
      have k3 : 0 ≤ ∫ s in u..v, z s :=
        intervalIntegral.integral_nonneg hv.1 (fun s _ => z0 s)
      rw [hT] at k1; linarith
    · rw [h4, y_end le_rfl]; simp
  have hE0 := Real.exp_pos 1
  have gm := gg_meas T
  have iprod : ∀ {f : ℝ → ℝ}, Measurable f → (∀ s, |f s| ≤ 1) → ∀ s t,
      IntervalIntegrable (fun s => gg T s * f s) volume s t := by
    intro f hf hf1
    refine ii1 (gm.mul hf) (fun s => ?_)
    rw [abs_mul]; exact mlo (gg_abs T s) (abs_nonneg _) (hf1 s)
  have yabs : ∀ s, |y s| ≤ 1 := fun s => by rw [abs_of_nonneg (y0 s)]; exact y1 s
  have step1 : Real.exp 1 * ∫ s in t₁..T, gg T s * y s ≤ ∫ s in t₁..T, gg T s * z s := by
    have izc : Continuous fun s => ∫ u in s..T, z u := by
      have : (fun s => ∫ u in s..T, z u) = fun s => - ∫ u in T..s, z u := by
        funext s; rw [intervalIntegral.integral_symm]
      rw [this]; exact (intervalIntegral.continuous_primitive iz T).neg
    have ggc : Continuous (gg T) := by unfold gg; fun_prop
    have e1 : ∫ s in t₁..T, gg T s * y s ≤ ∫ s in t₁..T, gg T s * ∫ u in s..T, z u :=
      intervalIntegral.integral_mono_on h1 (iprod ymeas yabs _ _)
        ((ggc.mul izc).intervalIntegrable _ _)
        (fun s hs => mul_le_mul_of_nonneg_left (step0 s hs) (gg_nonneg T s))
    have e2 : ∫ s in t₁..T, gg T s * ∫ u in s..T, z u =
        ∫ s in t₁..T, ∫ u in t₁..T, gg T s * (if s < u then z u else 0) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h1] at hs
      rw [intervalIntegral.integral_const_mul, cut_right zmeas zabs hs.1 hs.2]
    have e3 : ∫ s in t₁..T, ∫ u in t₁..T, gg T s * (if s < u then z u else 0) =
        ∫ u in t₁..T, ∫ s in t₁..T, gg T s * (if s < u then z u else 0) := by
      refine swapII (C := 1) ?_ ?_ h1 h1
      · refine (gm.comp measurable_fst).mul (Measurable.ite ?_ (zmeas.comp measurable_snd)
          measurable_const)
        exact measurableSet_lt measurable_fst measurable_snd
      · intro s u
        rw [abs_mul]
        refine mlo (gg_abs T s) (abs_nonneg _) ?_
        split_ifs
        · exact zabs u
        · simp
    have e4 : ∫ u in t₁..T, ∫ s in t₁..T, gg T s * (if s < u then z u else 0) =
        ∫ u in t₁..T, z u * ∫ s in t₁..u, gg T s := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le h1] at hu
      rw [← cut_left gm (gg_abs T) hu.1 hu.2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      split_ifs <;> ring
    have igc : Continuous fun u => ∫ s in t₁..u, gg T s :=
      intervalIntegral.continuous_primitive (ii1 gm (gg_abs T)) t₁
    have e5 : Real.exp 1 * ∫ u in t₁..T, z u * ∫ s in t₁..u, gg T s ≤
        ∫ u in t₁..T, gg T u * z u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h1 ?_ (iprod zmeas zabs _ _) ?_
      · exact ((iz _ _).mul_continuousOn igc.continuousOn).const_mul _
      · intro u hu
        have := gg_int hu.1 hu.2
        calc Real.exp 1 * (z u * ∫ s in t₁..u, gg T s)
            = z u * (Real.exp 1 * ∫ s in t₁..u, gg T s) := by ring
          _ = z u * (gg T u - gg T t₁) := by rw [this]
          _ ≤ gg T u * z u := by nlinarith [z0 u, gg_nonneg T t₁]
    calc Real.exp 1 * ∫ s in t₁..T, gg T s * y s
        ≤ Real.exp 1 * ∫ s in t₁..T, gg T s * ∫ u in s..T, z u :=
          mul_le_mul_of_nonneg_left e1 hE0.le
      _ ≤ _ := by rw [e2, e3, e4]; exact e5
  -- Step 2: levels
  have level : ∀ η ∈ Icc (0:ℝ) 1,
      (∑ j, ∫ s in t₁..ξ, gg T s * a j s * (if η < y (h j s) then 1 else 0)) -
        Real.exp 1 * ∫ s in t₁..T, gg T s * (if η < y s then 1 else 0)
        ≤ (n - 1) * M + gg T t₁ := by
    intro η hη
    set K : Set ℝ := {u | u ∈ Icc t₁ T ∧ (u = t₁ ∨ η < y u)} with hK
    have hKn : t₁ ∈ K := ⟨⟨le_rfl, h1⟩, Or.inl rfl⟩
    have hKb : BddAbove K := ⟨T, fun u hu => hu.1.2⟩
    set τ := sSup K with hτ
    have τ1 : t₁ ≤ τ := le_csSup hKb hKn
    have τ2 : τ ≤ T := csSup_le ⟨t₁, hKn⟩ fun u hu => hu.1.2
    have hm : ∀ {f : ℝ → ℝ}, Measurable f →
        Measurable fun s => if η < y (f s) then (1:ℝ) else 0 := fun hf =>
      Measurable.ite (measurableSet_lt measurable_const (ymeas.comp hf)) measurable_const
        measurable_const
    have r1 := all_terms (b := fun j s => if η < y (h j s) then 1 else 0) H hM hM1
      (fun j => hm (H.meas_h j)) (fun j s => by split_ifs <;> norm_num)
      (fun j s => by split_ifs <;> norm_num) (T := T) (t₁ := t₁) (τ := τ) (ξ := ξ)
      τ1 τ2 h2 (by
        intro j s hs hne
        have hη2 : η < y (h j s) := by
          by_contra hcon
          exact hne (by simp [hcon])
        have hle : h j s ≤ τ := by
          rcases lt_or_ge (h j s) t₁ with h3 | h3
          · linarith
          rcases lt_or_ge (h j s) T with h4 | h4
          · exact le_csSup hKb ⟨⟨h3, h4.le⟩, Or.inr hη2⟩
          · rw [y_end h4] at hη2; linarith [hη.1]
        have ia := ii1 (H.meas_a j) (fun s => by
          rw [abs_of_nonneg (H.nonneg j s)]; exact H.le_one j s)
        have k1 := intervalIntegral.integral_add_adjacent_intervals (ia (h j s) τ) (ia τ s)
        have k2 : 0 ≤ ∫ u in (h j s)..τ, a j u :=
          intervalIntegral.integral_nonneg hle (fun u _ => H.nonneg j u)
        have k3 : ∫ u in (h j s)..s, a j u ≤ ∑ i, ∫ u in (h i s)..s, a i u :=
          Finset.single_le_sum (f := fun i => ∫ u in (h i s)..s, a i u)
            (fun i _ => intervalIntegral.integral_nonneg (H.le i s) (fun u _ => H.nonneg i u))
            (Finset.mem_univ j)
        linarith [H.int s])
    have r2 : gg T τ - gg T t₁ ≤ Real.exp 1 * ∫ s in t₁..T, gg T s * (if η < y s then 1 else 0) := by
      rw [← gg_int τ1 τ2, ← cut_left gm (gg_abs T) τ1 τ2]
      refine mul_le_mul_of_nonneg_left ?_ hE0.le
      refine intervalIntegral.integral_mono_on h1 ?_ ?_ ?_
      · refine ii1 (Measurable.ite (measurableSet_lt measurable_id measurable_const) gm
          measurable_const) (fun s => ?_) _ _
        split_ifs
        · exact gg_abs T s
        · simp
      · exact iprod (hm measurable_id) (fun s => by split_ifs <;> simp) _ _
      · intro s hs
        by_cases hsτ : s < τ
        · obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup ⟨t₁, hKn⟩ hsτ
          have : η < y s := by
            rcases hu.2 with rfl | h5
            · linarith [hs.1]
            · exact h5.trans_le (yanti hsu.le)
          simp [hsτ, this]
        · simp only [hsτ, ite_false]
          refine mul_nonneg (gg_nonneg T s) ?_
          split_ifs <;> norm_num
    linarith
  -- Step 3: integrate over the levels
  have l1 : ∀ j, ∫ s in t₁..ξ, gg T s * a j s * y (h j s) = ∫ η in (0:ℝ)..1,
      ∫ s in t₁..ξ, gg T s * a j s * (if η < y (h j s) then 1 else 0) := by
    intro j
    refine layer (w := fun s => gg T s * a j s) (v := fun s => y (h j s))
      (gm.mul (H.meas_a j)) (fun s => ?_) (ymeas.comp (H.meas_h j))
      (fun s => y0 _) (fun s => y1 _) (h1.trans h2)
    rw [abs_mul]
    exact mlo (gg_abs T s) (abs_nonneg _) (by rw [abs_of_nonneg (H.nonneg j s)]; exact H.le_one j s)
  have l2 : ∫ s in t₁..T, gg T s * y s = ∫ η in (0:ℝ)..1,
      ∫ s in t₁..T, gg T s * (if η < y s then 1 else 0) :=
    layer gm (gg_abs T) ymeas y0 y1 h1
  have anti : ∀ {w v : ℝ → ℝ}, Measurable w → (∀ s, 0 ≤ w s) → (∀ s, w s ≤ 1) → Measurable v →
      ∀ {c d : ℝ}, c ≤ d → IntervalIntegrable
        (fun η => ∫ s in c..d, w s * (if η < v s then 1 else 0)) volume 0 1 := by
    intro w v hw hw0 hw1 hv c d hcd
    refine Antitone.intervalIntegrable fun η₁ η₂ h12 => ?_
    have i : ∀ η : ℝ, IntervalIntegrable (fun s => w s * (if η < v s then 1 else 0)) volume c d := by
      intro η
      refine ii1 (hw.mul (Measurable.ite (measurableSet_lt measurable_const hv) measurable_const
        measurable_const)) (fun s => ?_) c d
      rw [Pi.mul_apply, abs_mul]
      refine mlo (by rw [abs_of_nonneg (hw0 s)]; exact hw1 s) (abs_nonneg _) ?_
      split_ifs <;> simp
    refine intervalIntegral.integral_mono_on hcd (i η₂) (i η₁) fun s _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw0 s)
    by_cases h5 : η₂ < v s
    · simp [h5, h12.trans_lt h5]
    · simp only [h5, ite_false]; split_ifs <;> norm_num
  have ga0 : ∀ j s, 0 ≤ gg T s * a j s := fun j s => mul_nonneg (gg_nonneg T s) (H.nonneg j s)
  have ga1 : ∀ j s, gg T s * a j s ≤ 1 := fun j s =>
    mlo (gg_le_one T s) (H.nonneg j s) (H.le_one j s)
  have A1 : ∀ j, IntervalIntegrable (fun η => ∫ s in t₁..ξ, gg T s * a j s *
      (if η < y (h j s) then 1 else 0)) volume 0 1 := fun j =>
    anti (gm.mul (H.meas_a j)) (ga0 j) (ga1 j) (ymeas.comp (H.meas_h j)) (h1.trans h2)
  have A2 : IntervalIntegrable (fun η => ∫ s in t₁..T, gg T s *
      (if η < y s then 1 else 0)) volume 0 1 :=
    anti gm (gg_nonneg T) (gg_le_one T) ymeas h1
  have A3 : IntervalIntegrable (fun η => ∑ j, ∫ s in t₁..ξ, gg T s * a j s *
      (if η < y (h j s) then 1 else 0)) volume 0 1 := by
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun j η => ∫ s in t₁..ξ, gg T s * a j s * (if η < y (h j s) then 1 else 0))
      (fun j _ => A1 j)
    convert this using 1
    funext η; simp
  have B := intervalIntegral.integral_mono_on zero_le_one (A3.sub (A2.const_mul (Real.exp 1)))
    (intervalIntegrable_const (c := (n - 1) * M + gg T t₁)) level
  rw [intervalIntegral.integral_sub A3 (A2.const_mul _), intervalIntegral.integral_const_mul,
    ← l2, intervalIntegral.integral_finsetSum (fun j _ => A1 j), intervalIntegral.integral_const,
    sub_zero, one_smul] at B
  have B1 : ∑ j, ∫ η in (0:ℝ)..1, ∫ s in t₁..ξ, gg T s * a j s *
      (if η < y (h j s) then 1 else 0) = ∫ s in t₁..ξ, gg T s * z s := by
    rw [Finset.sum_congr rfl fun j _ => (l1 j).symm,
      ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _
      refine ii1 ((gm.mul (H.meas_a j)).mul (ymeas.comp (H.meas_h j))) (fun s => ?_) _ _
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [abs_mul]
      exact mlo (by rw [abs_of_nonneg (ga0 j s)]; exact ga1 j s) (abs_nonneg _) (yabs _)
  rw [B1, ← intervalIntegral.integral_add_adjacent_intervals (iprod zmeas zabs t₁ T)
    (iprod zmeas zabs T ξ)] at B
  have B2 : ∫ s in T..ξ, gg T s * z s = ∫ s in T..ξ, z s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h2] at hs
    simp [gg_of_ge hs.1]
  have B3 := fall T ξ h1 h2 le_rfl
  rw [hT] at B3
  rw [B2] at B
  linarith

end contraction

section stability
variable {n : ℕ} {M D : ℝ} {a h : Fin n → ℝ → ℝ}

lemma IsSolution.smul {t₀ : ℝ} {x : ℝ → ℝ} (hx : IsSolution a h t₀ x) (c : ℝ) :
    IsSolution a h t₀ (fun t => c * x t) := by
  refine ⟨measurable_const.mul hx.meas, continuousOn_const.mul hx.cont, fun s t hs hst => ?_⟩
  have e : ∫ u in s..t, ∑ j, a j u * (c * x (h j u)) =
      c * ∫ u in s..t, ∑ j, a j u * x (h j u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← mul_sub, hx.eq s t hs hst]; ring

lemma D_nonneg (H : Admissible M D a h) : 0 ≤ D := by
  by_contra hD
  have hn : n = 0 := by
    by_contra hn
    have j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    linarith [H.bdd j 0, H.le j 0]
  subst hn
  have := H.sum_one 0
  simp at this

lemma decay_pos (H : Admissible M D a h) (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1) {W ρ : ℝ}
    (hW : 0 ≤ W) (hρ : (n - 1) * M + Real.exp (-(Real.exp 1 * W)) ≤ ρ) (hρ2 : 1 / 2 ≤ ρ)
    {x : ℝ → ℝ} {t₀ s t B : ℝ} (hx : IsSolution a h t₀ x) (hs : t₀ ≤ s)
    (hst : s + (W + 3 * D + 1) ≤ t) (hB : ∀ u ∈ Icc s t, |x u| ≤ B) (hpos : 0 < x t) :
    x t ≤ ρ * B := by
  have hD := D_nonneg H
  have hB0 : 0 < B := lt_of_lt_of_le hpos ((le_abs_self _).trans (hB t ⟨by linarith, le_rfl⟩))
  set r := s + D + W with hr
  have hrt : r ≤ t := by linarith
  have hc : ContinuousOn x (Icc r t) :=
    hx.cont.mono fun u hu => show t₀ ≤ u by linarith [hu.1]
  -- a nonpositive value forces a later zero
  have ivt : ∀ u ∈ Icc r t, x u ≤ 0 → ∃ v ∈ Icc u t, x v = 0 := by
    intro u hu hxu
    have := intermediate_value_Icc hu.2 (hc.mono (Icc_subset_Icc_left hu.1))
    obtain ⟨v, hv, hv2⟩ := this ⟨hxu, hpos.le⟩
    exact ⟨v, hv, hv2⟩
  by_cases hz : ∃ u ∈ Icc r t, x u = 0
  · set K := Icc r t ∩ x ⁻¹' {0} with hK
    have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hKn : K.Nonempty := by
      obtain ⟨u, hu, hu2⟩ := hz
      exact ⟨u, hu, hu2⟩
    set T := sSup K with hT
    have hTK : T ∈ K := hKc.sSup_mem hKn
    have hT0 : x T = 0 := hTK.2
    have hafter : ∀ u ∈ Icc T t, 0 ≤ x u := by
      intro u hu
      by_contra hneg
      push Not at hneg
      obtain ⟨v, hv, hv2⟩ := ivt u ⟨hTK.1.1.trans hu.1, hu.2⟩ hneg.le
      have : v ≤ T := le_csSup hKc.bddAbove
        ⟨⟨hTK.1.1.trans (hu.1.trans hv.1), hv.2⟩, hv2⟩
      have huv : u = T := le_antisymm (hv.1.trans this) hu.1
      rw [huv, hT0] at hneg; exact lt_irrefl _ hneg
    have hsol := hx.smul (-(1 / B))
    have bd : ∀ u ∈ Icc s t, |-(1 / B) * x u| ≤ 1 := by
      intro u hu
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / B), one_div,
        inv_mul_le_iff₀ hB0, mul_one]
      exact hB u hu
    have hT1 := hTK.1.1
    have k := key H hM hM1 hsol (t₁ := T - W) (T := T) (ξ := t) (C := 1) (by linarith)
      (by linarith) hTK.1.2 (fun u hu => bd u ⟨by linarith [hu.1], hu.2⟩)
      (fun u hu => (le_abs_self _).trans (bd u ⟨by linarith [hu.1], hu.2.trans hTK.1.2⟩))
      (by rw [hT0, mul_zero])
      (fun u hu => by
        have := hafter u hu
        have h2 : 0 < 1 / B := by positivity
        nlinarith)
    rw [gg_of_le (by linarith)] at k
    have e : T - (T - W) = W := by ring
    rw [e] at k
    have k2 : 1 / B * x t ≤ ρ := by linarith
    rwa [one_div, inv_mul_le_iff₀ hB0, mul_comm] at k2
  · push Not at hz
    have hp : ∀ u ∈ Icc r t, 0 < x u := by
      intro u hu
      by_contra hneg
      push Not at hneg
      obtain ⟨v, hv, hv2⟩ := ivt u hu hneg
      exact hz v ⟨hu.1.trans hv.1, hv.2⟩ hv2
    have ii : ∀ u v, r + D ≤ u → u ≤ v → v ≤ t →
        IntervalIntegrable (fun u => ∑ j, a j u * x (h j u)) volume u v := by
      intro u v hu huv hv
      exact rhs_ii H hx.meas huv (C := B) fun w hw => hB w ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have dec : ∀ u v, r + D ≤ u → u ≤ v → v ≤ t → x v ≤ x u := by
      intro u v hu huv hv
      have e := hx.eq u v (by linarith) huv
      have : 0 ≤ ∫ w in u..v, ∑ j, a j w * x (h j w) :=
        intervalIntegral.integral_nonneg huv fun w hw => Finset.sum_nonneg fun j _ =>
          mul_nonneg (H.nonneg j w) (hp _ ⟨by linarith [H.bdd j w, hw.1],
            by linarith [H.le j w, hw.2]⟩).le
      linarith
    have e := hx.eq (t - 1) t (by linarith) (by linarith)
    have l : ∫ _ in (t - 1)..t, x t ≤ ∫ w in (t - 1)..t, ∑ j, a j w * x (h j w) := by
      refine intervalIntegral.integral_mono_on (by linarith) (by simp)
        (ii _ _ (by linarith) (by linarith) le_rfl) fun w hw => ?_
      calc x t = ∑ j, a j w * x t := by rw [← Finset.sum_mul, H.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (dec _ _ (by linarith [H.bdd j w, hw.1]) (by linarith [H.le j w, hw.2]) le_rfl)
            (H.nonneg j w)
    rw [intervalIntegral.integral_const, smul_eq_mul] at l
    have b := (le_abs_self _).trans (hB (t - 1) ⟨by linarith, by linarith⟩)
    nlinarith

lemma decay (H : Admissible M D a h) (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1) {W ρ : ℝ}
    (hW : 0 ≤ W) (hρ : (n - 1) * M + Real.exp (-(Real.exp 1 * W)) ≤ ρ) (hρ2 : 1 / 2 ≤ ρ)
    {x : ℝ → ℝ} {t₀ s t B : ℝ} (hx : IsSolution a h t₀ x) (hs : t₀ ≤ s)
    (hst : s + (W + 3 * D + 1) ≤ t) (hB : ∀ u ∈ Icc s t, |x u| ≤ B) :
    |x t| ≤ ρ * B := by
  have hD := D_nonneg H
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t ⟨by linarith, le_rfl⟩)
  rcases lt_trichotomy (x t) 0 with h0 | h0 | h0
  · have := decay_pos H hM hM1 hW hρ hρ2 (hx.smul (-1)) hs hst
      (fun u hu => by rw [abs_mul]; simpa using hB u hu) (by linarith)
    rw [abs_of_neg h0]; linarith
  · rw [h0, abs_zero]; exact mul_nonneg (by linarith) hB0
  · rw [abs_of_pos h0]; exact decay_pos H hM hM1 hW hρ hρ2 hx hs hst hB h0

/-- Growth on a finite interval. -/
lemma growth (H : Admissible M D a h) {x : ℝ → ℝ} {t₀ B : ℝ} (hx : IsSolution a h t₀ x)
    (hB : ∀ u ≤ t₀, |x u| ≤ B) (k : ℕ) : ∀ u ≤ t₀ + k / 2, |x u| ≤ 2 ^ k * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t₀ le_rfl)
  induction k with
  | zero => intro u hu; simpa using hB u (by simpa using hu)
  | succ k ih =>
    set s := t₀ + (k : ℝ) / 2 with hs
    set C := 2 ^ k * B with hC
    have hC0 : 0 ≤ C := by positivity
    have hk0 : (0:ℝ) ≤ k / 2 := by positivity
    have hs0 : t₀ ≤ s := by linarith
    have e2 : t₀ + ((k + 1 : ℕ) : ℝ) / 2 = s + 1 / 2 := by push_cast; ring
    have e3 : (2:ℝ) ^ (k + 1) * B = 2 * C := by rw [hC]; ring
    rw [e2, e3]
    have hca : ContinuousOn (fun u => |x u|) (Icc s (s + 1/2)) :=
      (hx.cont.mono fun u (hu : u ∈ Icc s (s + 1/2)) => show t₀ ≤ u from hs0.trans hu.1).abs
    obtain ⟨v, hv, hvm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : s ≤ s + 1/2)) hca
    have hvm' : ∀ u ∈ Icc s (s + 1/2), |x u| ≤ |x v| := fun u hu => hvm hu
    have main : |x v| ≤ 2 * C := by
      by_contra hcon
      push Not at hcon
      have all : ∀ u ≤ v, |x u| ≤ |x v| := by
        intro u hu
        rcases le_total u s with h1 | h1
        · linarith [ih u h1]
        · exact hvm' u ⟨h1, hu.trans hv.2⟩
      have e := hx.eq s v hs0 hv.1
      have nb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := v)
        (f := fun u => ∑ j, a j u * x (h j u)) (C := |x v|) (fun u hu => by
          rw [uIoc_of_le hv.1] at hu
          rw [Real.norm_eq_abs]
          calc |∑ j, a j u * x (h j u)| ≤ ∑ j, |a j u * x (h j u)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j, a j u * |x v| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (H.nonneg j u)]
              exact mul_le_mul_of_nonneg_left (all _ ((H.le j u).trans hu.2)) (H.nonneg j u)
            _ = |x v| := by rw [← Finset.sum_mul, H.sum_one, one_mul])
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1] : 0 ≤ v - s)] at nb
      have h3 : |x v| ≤ |x s| + |x v| * (v - s) := by
        have : x v = x s + -(∫ u in s..v, ∑ j, a j u * x (h j u)) := by linarith
        calc |x v| = |x s + -(∫ u in s..v, ∑ j, a j u * x (h j u))| := by rw [← this]
          _ ≤ |x s| + |-(∫ u in s..v, ∑ j, a j u * x (h j u))| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; linarith
      have h4 := ih s le_rfl
      have h5 : |x v| * (v - s) ≤ |x v| * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hv.2]) (abs_nonneg _)
      linarith
    intro u hu
    rcases le_total u s with h1 | h1
    · linarith [ih u h1]
    · exact (hvm' u ⟨h1, hu⟩).trans main

/-- Uniform exponential stability of all normalised equations with `n` terms and bound `M`. -/
def UES (n : ℕ) (M : ℝ) : Prop :=
  ∀ D : ℝ, ∃ K ν : ℝ, 0 < ν ∧ ∀ a h : Fin n → ℝ → ℝ, Admissible M D a h →
    ∀ (t₀ B : ℝ) (x : ℝ → ℝ), IsSolution a h t₀ x → (∀ t ≤ t₀, |x t| ≤ B) →
      ∀ t, t₀ ≤ t → |x t| ≤ K * B * Real.exp (-ν * (t - t₀))

theorem stable (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 ≤ M) (hM1 : Real.exp 1 * M ≤ 1)
    (hM2 : (n - 1) * M < 1) : UES n M := by
  intro D
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  set θ := ((n:ℝ) - 1) * M with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg (by linarith) hM
  set ρ := (1 + θ) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ2 : 1 / 2 ≤ ρ := by rw [hρ]; linarith
  set W := 2 / (1 - θ) with hW
  have h1θ : 0 < 1 - θ := by linarith
  have hW0 : 0 < W := by positivity
  have hE1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hexp : Real.exp (-(Real.exp 1 * W)) ≤ (1 - θ) / 2 := by
    calc Real.exp (-(Real.exp 1 * W)) ≤ Real.exp (-W) := Real.exp_le_exp.2 (by nlinarith)
      _ = (Real.exp W)⁻¹ := Real.exp_neg W
      _ ≤ W⁻¹ := inv_anti₀ hW0 (by linarith [Real.add_one_le_exp W])
      _ = (1 - θ) / 2 := by rw [hW, inv_div]
  have hρW : θ + Real.exp (-(Real.exp 1 * W)) ≤ ρ := by rw [hρ]; linarith
  set L := W + 3 * max D 0 + 1 with hL
  have hL0 : 0 < L := by have := le_max_right D 0; linarith
  set k0 : ℕ := ⌈2 * L⌉₊ with hk0
  have hlog : Real.log ρ < 0 := Real.log_neg (by linarith) hρ1
  refine ⟨2 ^ k0 * Real.exp (-Real.log ρ), -Real.log ρ / L, div_pos (by linarith) hL0, ?_⟩
  intro a h H t₀ B x hx hB t ht
  have hD := D_nonneg H
  have hmax : max D 0 = D := max_eq_left hD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t₀ le_rfl)
  set B' := 2 ^ k0 * B with hB'
  have hB'0 : 0 ≤ B' := by positivity
  have start : ∀ u ≤ t₀ + L, |x u| ≤ B' := by
    intro u hu
    refine growth H hx hB k0 u (hu.trans ?_)
    have := Nat.le_ceil (2 * L)
    linarith
  have bounded : ∀ u, |x u| ≤ B' := by
    intro u
    rcases le_total u (t₀ + L) with h1 | h1
    · exact start u h1
    have hca : ContinuousOn (fun w => |x w|) (Icc t₀ u) :=
      (hx.cont.mono fun w (hw : w ∈ Icc t₀ u) => show t₀ ≤ w from hw.1).abs
    obtain ⟨v, hv, hvm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : t₀ ≤ u)) hca
    have hvm' : ∀ w ∈ Icc t₀ u, |x w| ≤ |x v| := fun w hw => hvm hw
    refine (hvm' u ⟨by linarith, le_rfl⟩).trans ?_
    rcases le_total v (t₀ + L) with h2 | h2
    · exact start v h2
    · have := decay H hM hM1 hW0.le hρW hρ2 hx le_rfl (s := t₀) (t := v) (B := |x v|)
        (by rw [hL, hmax] at h2; linarith) (fun w hw => hvm' w ⟨hw.1, hw.2.trans hv.2⟩)
      nlinarith [abs_nonneg (x v)]
  have iter : ∀ k : ℕ, ∀ u, t₀ + k * L ≤ u → |x u| ≤ ρ ^ k * B' := by
    intro k
    induction k with
    | zero => intro u _; simpa using bounded u
    | succ k ih =>
      intro u hu
      have hk : t₀ ≤ t₀ + k * L := by
        have : 0 ≤ (k:ℝ) * L := by positivity
        linarith
      have := decay H hM hM1 hW0.le hρW hρ2 hx hk (t := u) (B := ρ ^ k * B')
        (by push_cast at hu; rw [hL, hmax] at hu ⊢; linarith) (fun w hw => ih w hw.1)
      calc |x u| ≤ ρ * (ρ ^ k * B') := this
        _ = ρ ^ (k + 1) * B' := by ring
  have hq0 : 0 ≤ (t - t₀) / L := div_nonneg (by linarith) hL0.le
  set k := ⌊(t - t₀) / L⌋₊ with hk
  have hk1 : (k:ℝ) ≤ (t - t₀) / L := Nat.floor_le hq0
  have hk2 : (t - t₀) / L < k + 1 := Nat.lt_floor_add_one _
  have f := iter k t (by rw [le_div_iff₀ hL0] at hk1; linarith)
  have g : ρ ^ k ≤ Real.exp (-Real.log ρ) * Real.exp (-(-Real.log ρ / L) * (t - t₀)) := by
    rw [← Real.exp_add]
    calc ρ ^ k = Real.exp (k * Real.log ρ) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : -(-Real.log ρ / L) * (t - t₀) = Real.log ρ * ((t - t₀) / L) := by ring
          rw [this]; nlinarith
  calc |x t| ≤ ρ ^ k * B' := f
    _ ≤ (Real.exp (-Real.log ρ) * Real.exp (-(-Real.log ρ / L) * (t - t₀))) * B' :=
        mul_le_mul_of_nonneg_right g hB'0
    _ = _ := by rw [hB']; ring

end stability

/-! ### Two terms: an example with bound `4/5` -/
section two

noncomputable def X2 (s : ℝ) : ℝ :=
  if s ≤ 8 / 5 then 1 - s else -3 / 5 - ((s - 8 / 5) - (s - 8 / 5) ^ 2 / 2)
noncomputable def X2' (s : ℝ) : ℝ := if s < 8 / 5 then -1 else -(1 - (s - 8 / 5))
noncomputable def a2 : Fin 2 → ℝ → ℝ :=
  ![fun t => if 4 / 5 ≤ st (12 / 5) t ∧ st (12 / 5) t < 8 / 5 then 0 else 1,
    fun t => if 4 / 5 ≤ st (12 / 5) t ∧ st (12 / 5) t < 8 / 5 then 1 else 0]
noncomputable def h2 : Fin 2 → ℝ → ℝ :=
  ![fun t => if st (12 / 5) t < 4 / 5 then t - st (12 / 5) t
      else if st (12 / 5) t < 8 / 5 then t else t - 8 / 5,
    fun t => if 4 / 5 ≤ st (12 / 5) t ∧ st (12 / 5) t < 8 / 5 then t - st (12 / 5) t else t]

lemma P2 : (0:ℝ) < 12 / 5 := by norm_num

lemma mid_meas : MeasurableSet {t | 4 / 5 ≤ st (12 / 5) t ∧ st (12 / 5) t < 8 / 5} :=
  (measurableSet_le measurable_const (st_meas P2)).inter
    (measurableSet_lt (st_meas P2) measurable_const)

lemma a2_meas (j) : Measurable (a2 j) := by
  fin_cases j
  · exact Measurable.ite mid_meas measurable_const measurable_const
  · exact Measurable.ite mid_meas measurable_const measurable_const

lemma a2_abs (j) (t : ℝ) : |a2 j t| ≤ 1 := by
  fin_cases j <;> simp only [a2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> split_ifs <;> simp

lemma a2_int (t : ℝ) : ∑ j, ∫ u in (h2 j t)..t, a2 j u ≤ 4 / 5 := by
  have g0 := st_nonneg P2 t
  have g1 := st_lt P2 t
  have ph := fun u h1 h2 => (phase P2 t (u := u) h1 h2).2
  rw [Fin.sum_univ_two]
  rcases lt_or_ge (st (12 / 5) t) (4 / 5) with c1 | c1
  · have e1 : h2 1 t = t := by simp [h2, not_le.2 c1]
    have e0 : h2 0 t = t - st (12 / 5) t := by simp [h2, c1]
    rw [e1, e0, intervalIntegral.integral_same, add_zero]
    refine (int_tail (a2_meas 0) (a2_abs 0) le_rfl (by linarith) (fun u hu => ?_)).trans
      (by linarith)
    simp at hu
  rcases lt_or_ge (st (12 / 5) t) (8 / 5) with c2 | c2
  · have e1 : h2 1 t = t - st (12 / 5) t := by simp [h2, c1, c2]
    have e0 : h2 0 t = t := by simp [h2, not_lt.2 c1, c2]
    rw [e1, e0, intervalIntegral.integral_same, zero_add]
    refine (int_tail (a2_meas 1) (a2_abs 1) (d := t - st (12 / 5) t + 4 / 5) (by linarith)
      (by linarith) (fun u hu => ?_)).trans (by linarith)
    have := ph u hu.1 (by linarith [hu.2])
    have n1 : ¬ (4 / 5 ≤ st (12 / 5) u) := by rw [this]; linarith [hu.2]
    simp [a2, n1]
  · have e1 : h2 1 t = t := by simp [h2, not_lt.2 c2]
    have e0 : h2 0 t = t - 8 / 5 := by simp [h2, not_lt.2 c1, not_lt.2 c2]
    rw [e1, e0, intervalIntegral.integral_same, add_zero]
    have i := ii1 (a2_meas 0) (a2_abs 0)
    rw [← intervalIntegral.integral_add_adjacent_intervals (i _ (t - st (12 / 5) t + 4 / 5))
      (i _ _)]
    have k1 := int_tail (a2_meas 0) (a2_abs 0) (c := t - 8 / 5) (d := t - 8 / 5)
      (t := t - st (12 / 5) t + 4 / 5) le_rfl (by linarith) (fun u hu => by simp at hu)
    have k2 := int_tail (a2_meas 0) (a2_abs 0) (c := t - st (12 / 5) t + 4 / 5)
      (d := t - st (12 / 5) t + 8 / 5) (t := t) (by linarith) (by linarith) (fun u hu => by
        have := ph u (by linarith [hu.1]) (by linarith [hu.2])
        have n1 : 4 / 5 ≤ st (12 / 5) u ∧ st (12 / 5) u < 8 / 5 := by
          rw [this]; constructor <;> linarith [hu.1, hu.2]
        simp [a2, n1])
    linarith

lemma a2_adm : Admissible (4 / 5) (12 / 5) a2 h2 := by
  refine ⟨a2_meas, ?_, ?_, ?_, ?_, ?_, a2_int⟩
  · intro j
    fin_cases j
    · exact Measurable.ite (measurableSet_lt (st_meas P2) measurable_const)
        (measurable_id.sub (st_meas P2))
        (Measurable.ite (measurableSet_lt (st_meas P2) measurable_const) measurable_id
          (measurable_id.sub_const _))
    · exact Measurable.ite mid_meas (measurable_id.sub (st_meas P2)) measurable_id
  · intro j t
    fin_cases j <;> simp only [a2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> split_ifs <;> norm_num
  · intro t
    rw [Fin.sum_univ_two]
    simp only [a2, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> norm_num
  · intro j t
    have g0 := st_nonneg P2 t
    fin_cases j <;> simp only [h2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> split_ifs <;> linarith
  · intro j t
    have g1 := st_lt P2 t
    fin_cases j <;> simp only [h2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> split_ifs <;> linarith

lemma X2_cont : Continuous X2 := by
  unfold X2
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  have hx' : x = 8 / 5 := hx
  rw [hx']; norm_num

lemma X2_deriv {s : ℝ} (hs : s ∉ ({8 / 5} : Set ℝ)) : HasDerivAt X2 (X2' s) s := by
  rcases lt_or_gt_of_ne (show s ≠ 8 / 5 from hs) with h | h
  · rw [X2', ite_eq_left h]
    exact ((hasDerivAt_id' s).const_sub 1).congr_of_eventuallyEq (f₁ := X2) (by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact ite_eq_left (le_of_lt hu))
  · rw [X2', ite_eq_right (not_lt.2 h.le)]
    have d0 : HasDerivAt (fun u : ℝ => u - 8 / 5) 1 s := (hasDerivAt_id' s).sub_const _
    have d := (d0.fun_sub ((d0.fun_mul d0).div_const 2)).const_sub (-3 / 5)
    have d2 := d.congr_of_eventuallyEq (f₁ := X2) (by
      filter_upwards [Ioi_mem_nhds h] with u hu
      rw [X2, ite_eq_right (not_le.2 hu)]; ring)
    convert d2 using 1; ring

lemma X2_rhs (t : ℝ) : (-(27 / 25 : ℝ)) ^ kk (12 / 5) t * X2' (st (12 / 5) t) =
    -∑ j, a2 j t * xg (12 / 5) (27 / 25) X2 (h2 j t) := by
  have g0 := st_nonneg P2 t
  have g1 := st_lt P2 t
  have x0 : X2 0 = 1 := by norm_num [X2]
  have hs : xg (12 / 5) (27 / 25) X2 (t - st (12 / 5) t) = (-(27 / 25 : ℝ)) ^ kk (12 / 5) t := by
    rw [xg_in P2 t le_rfl (by linarith), sub_self, x0, mul_one]
  rw [Fin.sum_univ_two]
  rcases lt_or_ge (st (12 / 5) t) (4 / 5) with c1 | c1
  · have c2 : st (12 / 5) t < 8 / 5 := by linarith
    simp [a2, h2, not_le.2 c1, c1, hs, X2', c2]
  rcases lt_or_ge (st (12 / 5) t) (8 / 5) with c2 | c2
  · simp [a2, h2, c1, c2, hs, X2']
  · have hr : xg (12 / 5) (27 / 25) X2 (t - 8 / 5) =
        (-(27 / 25 : ℝ)) ^ kk (12 / 5) t * (1 - (st (12 / 5) t - 8 / 5)) := by
      rw [xg_in P2 t (by linarith) (by linarith), X2, ite_eq_left (by linarith)]
      ring
    simp only [a2, h2, Matrix.cons_val_zero, Matrix.cons_val_one, c1, not_lt.2 c1, not_lt.2 c2,
      and_false, ite_false, hr, X2']
    ring

/-- Two terms and `Q ≤ 4/5`: a solution whose maxima grow by the factor `27/25`. -/
theorem unstable_two : ∃ (D : ℝ) (a h : Fin 2 → ℝ → ℝ) (x : ℝ → ℝ), Admissible (4 / 5) D a h ∧
      IsSolution a h 0 x ∧ Continuous x ∧ (∀ t ≤ 0, |x t| ≤ 1) ∧
        ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  have hq : (1:ℝ) < 27 / 25 := by norm_num
  have x0 : X2 0 = 1 := by norm_num [X2]
  have x1 : X2 (12 / 5) = -(27 / 25) := by norm_num [X2]
  refine ⟨_, _, _, xg (12 / 5) (27 / 25) X2, a2_adm,
    xg_sol a2_adm P2 hq x0 x1 X2_cont (Set.countable_singleton (8 / 5))
      (fun s _ hs => X2_deriv hs) (fun t _ _ => X2_rhs t) 0,
    xg_cont P2 hq x0 x1 X2_cont, fun t ht => xg_bdd P2 hq x0 ?_ ht, xg_unbdd P2 hq x0 x1⟩
  intro s h1 h2
  rw [abs_le]
  unfold X2
  split_ifs with hs
  · constructor <;> linarith
  · push Not at hs
    constructor <;> nlinarith

end two

/-- An unbounded solution excludes uniform exponential stability. -/
lemma not_UES {n : ℕ} {M : ℝ} (H : ∃ (D : ℝ) (a h : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
      Admissible M D a h ∧ IsSolution a h 0 x ∧ Continuous x ∧ (∀ t ≤ 0, |x t| ≤ 1) ∧
        ∀ C, ∃ t, 0 ≤ t ∧ C < |x t|) : ¬ UES n M := by
  rintro U
  obtain ⟨D, a, h, x, H1, H2, _, H4, H5⟩ := H
  obtain ⟨K, ν, hν, hK⟩ := U D
  obtain ⟨t, ht, hC⟩ := H5 (max K 0)
  have h1 := hK a h H1 0 1 x H2 H4 t ht
  have h2 : Real.exp (-ν * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h3 := Real.exp_pos (-ν * (t - 0))
  have h4 : K * 1 * Real.exp (-ν * (t - 0)) ≤ max K 0 := by
    have := le_max_left K 0
    have := le_max_right K 0
    calc K * 1 * Real.exp (-ν * (t - 0)) ≤ max K 0 * Real.exp (-ν * (t - 0)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) h3.le
      _ ≤ max K 0 * 1 := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max K 0 := mul_one _
  linarith

/-- **The question.** For every number `n ≥ 2` of terms a bound below `1` does not suffice. -/
theorem no_for_two_or_more (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∃ (D : ℝ) (a h : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
      Admissible M D a h ∧ IsSolution a h 0 x ∧ Continuous x ∧ (∀ t ≤ 0, |x t| ≤ 1) ∧
        ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  rcases hn.eq_or_lt with rfl | hn
  · exact ⟨4 / 5, by norm_num, by norm_num, unstable_two⟩
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    exact ⟨3 / 4, by norm_num, by norm_num, unstable N (3 / 4) (by norm_num) (by linarith)⟩

/-! ### The exact constant for four or more terms -/

lemma exp_one_lt_three' : Real.exp 1 < 3 := by
  have h1 : (5:ℝ) / 6 ≤ Real.exp (-(1 / 6)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : ((5:ℝ) / 6) ^ 6 ≤ Real.exp (-(1 / 6)) ^ 6 := by gcongr
  rw [← Real.exp_natCast_mul] at h2
  have h3 : ((6:ℕ):ℝ) * (-(1 / 6)) = -1 := by norm_num
  rw [h3] at h2
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos 1
  nlinarith

lemma e_mul_le {n : ℕ} (hn : 4 ≤ n) {M : ℝ} (hM : M < 1 / ((n:ℝ) - 1)) :
    Real.exp 1 * M ≤ 1 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : M < 1 / 3 := hM.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have := exp_one_lt_three'
  have := Real.exp_pos 1
  nlinarith

/-- **Theorem.** For `n ≥ 4` the best constant is `1/(n-1)`: below it all equations are uniformly
exponentially stable, above it there is an equation with an unbounded solution. -/
theorem best_constant (n : ℕ) (hn : 4 ≤ n) :
    (∀ M : ℝ, 0 ≤ M → M < 1 / ((n:ℝ) - 1) → UES n M) ∧
    (∀ M : ℝ, 1 / ((n:ℝ) - 1) < M → ∃ (D : ℝ) (a h : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
      Admissible M D a h ∧ IsSolution a h 0 x ∧ Continuous x ∧ (∀ t ≤ 0, |x t| ≤ 1) ∧
        ∀ C, ∃ t, 0 ≤ t ∧ C < |x t|) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n - 1 := by linarith
  constructor
  · intro M hM0 hM
    refine stable n (by omega) M hM0 (e_mul_le hn hM) ?_
    rw [lt_div_iff₀ h1] at hM; linarith
  · intro M hM
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hM0 : 0 < M := lt_trans (by positivity) hM
    refine unstable N M hM0 ?_
    rw [div_lt_iff₀ h1] at hM; push_cast at hM; linarith

/-- The same statement as a least upper bound. -/
theorem best_constant_isLUB (n : ℕ) (hn : 4 ≤ n) :
    IsLUB {M : ℝ | 0 ≤ M ∧ UES n M} (1 / ((n:ℝ) - 1)) := by
  obtain ⟨h1, h2⟩ := best_constant n hn
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < 1 / ((n:ℝ) - 1) := one_div_pos.2 (by linarith)
  constructor
  · rintro M ⟨_, hM⟩
    by_contra hcon
    exact not_UES (h2 M (not_le.1 hcon)) hM
  · intro b hb
    by_contra hcon
    push Not at hcon
    have hb0 : 0 ≤ b := hb ⟨le_rfl, h1 0 le_rfl hpos⟩
    have := hb (a := (b + 1 / ((n:ℝ) - 1)) / 2) ⟨by linarith, h1 _ (by linarith) (by linarith)⟩
    linarith

/-- Sanity check: the class is not empty. For all `n ≥ 1`, `M ≥ 0` and `D ≥ 0` it contains an
equation with the nonzero solution `exp (-t)`. -/
theorem class_nonempty (n : ℕ) (hn : 1 ≤ n) (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ a h : Fin n → ℝ → ℝ, Admissible M D a h ∧ IsSolution a h 0 (fun t => Real.exp (-t)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hs : ∀ c : ℝ, ∑ _j : Fin n, 1 / (n:ℝ) * c = c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨fun _ _ => 1 / n, fun _ t => t, ⟨fun _ => measurable_const, fun _ => measurable_id,
    fun _ _ => by positivity, fun _ => by simpa using hs 1, fun _ _ => le_rfl,
    fun _ t => by linarith, fun t => by simpa using hM⟩,
    ⟨(Real.continuous_exp.comp continuous_neg).measurable,
      (Real.continuous_exp.comp continuous_neg).continuousOn, fun s t _ _ => ?_⟩⟩
  simp only [hs]
  have hd : ∀ u ∈ uIcc s t, HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (-(Real.exp (-u) * -1)) u :=
      ((hasDerivAt_id u).neg.exp).neg
    have h2 : -(Real.exp (-u) * -1) = Real.exp (-u) := by ring
    rwa [h2] at h1
  rw [integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  ring

end OAMD.DelayConstant
