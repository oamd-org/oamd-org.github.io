import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The worst-case gain of a switched system as a function of the dwell time

`gain P τ` is the smallest `γ` such that the output energy is at most `γ²` times the input
energy, for all inputs of finite energy and all switching signals with dwell time `τ`.
The definitions follow Problem 4.1 of *Unsolved Problems in Mathematical Systems and Control
Theory* (Hespanha, 2004), with one input, one output and no direct term.

* `gain_twoSys`, `gain_twoSys_zero`, `gain_not_convex`: a system with gain `τ / sinh τ`.
* `gain_jumpSys`, `gain_not_continuous`: a system whose gain jumps from `∞` to `1`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OAMD.DwellGain

/-! ## 1. Definitions and the product rule -/

section Part1
/-- Matrices of finitely or infinitely many modes, with one input and one output. -/
structure SwitchedSystem (ι : Type) (n : ℕ) where
  A : ι → Matrix (Fin n) (Fin n) ℝ
  B : ι → Fin n → ℝ
  C : ι → Fin n → ℝ

/-- `σ` is piecewise constant with switching times in `S`; two switching times are at least `τ` apart.
The values at the switching times themselves are free. -/
def DwellSignal {ι : Type} (τ : ℝ) (σ : ℝ → ι) : Prop :=
  ∃ S : Set ℝ, (∀ T, (S ∩ Icc 0 T).Finite) ∧
    (∀ a ∈ S, ∀ b ∈ S, a < b → τ ≤ b - a) ∧
    ∀ a b, 0 ≤ a → a < b → Disjoint S (Ioo a b) → ∃ p, ∀ t ∈ Ioo a b, σ t = p

variable {ι : Type} {n : ℕ}

/-- Component `i` of `A_σ x + B_σ u` at time `s`. -/
def rhs (P : SwitchedSystem ι n) (σ : ℝ → ι) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (i : Fin n)
    (s : ℝ) : ℝ :=
  (P.A (σ s)).mulVec (x s) i + u s * P.B (σ s) i

/-- `x` solves `x' = A_σ x + B_σ u`, `x(0) = 0`, as an integral equation. -/
def IsSolution (P : SwitchedSystem ι n) (σ : ℝ → ι) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, IntervalIntegrable (rhs P σ u x i) volume 0 t ∧
    x t i = ∫ s in (0 : ℝ)..t, rhs P σ u x i s

/-- The output `C_σ x`. -/
def output (P : SwitchedSystem ι n) (σ : ℝ → ι) (x : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  P.C (σ s) ⬝ᵥ x s

/-- The energy `∫₀^∞ f(t)² dt`. -/
noncomputable def energy (f : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ 2

/-- The energy inequality with constant `γ`, for all signals, inputs and solutions. -/
def IsGainBound (P : SwitchedSystem ι n) (τ : ℝ) (γ : ℝ≥0∞) : Prop :=
  ∀ (σ : ℝ → ι) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ), DwellSignal τ σ →
    MemLp u 2 (volume.restrict (Ioi 0)) → IsSolution P σ u x →
    energy (output P σ x) ≤ γ ^ 2 * energy u

/-- The gain at dwell time `τ`. -/
noncomputable def gain (P : SwitchedSystem ι n) (τ : ℝ) : ℝ≥0∞ :=
  sInf {γ : ℝ≥0∞ | IsGainBound P τ γ}

/-! ### Product rule for primitives of integrable functions -/

theorem prod_primitive {a b : ℝ} (hab : a ≤ b) {f g F G : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, f s)
    (hG : ∀ t ∈ Icc a b, G t = G a + ∫ s in a..t, g s) :
    F b * G b - F a * G a = ∫ t in a..b, (f t * G t + F t * g t) := by
  have hf' : Integrable f (volume.restrict (Ioc a b)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
  have hg' : Integrable g (volume.restrict (Ioc a b)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg
  set μ := volume.restrict (Ioc a b) with hμ
  have hfg : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (μ.prod μ) := hf'.mul_prod hg'
  have hD : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
  have h1 : Integrable ({z : ℝ × ℝ | z.2 ≤ z.1}.indicator fun z => f z.1 * g z.2) (μ.prod μ) :=
    hfg.indicator hD
  have h2 : Integrable ({z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator fun z => f z.1 * g z.2) (μ.prod μ) :=
    hfg.indicator hD.compl
  have hsum : ∫ z, f z.1 * g z.2 ∂(μ.prod μ) =
      (∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => f z.1 * g z.2) z ∂(μ.prod μ)) +
      ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator (fun z => f z.1 * g z.2) z ∂(μ.prod μ) := by
    rw [← integral_add h1 h2]
    congr 1; ext z
    by_cases hz : z.2 ≤ z.1 <;> simp [indicator, hz]
  have e1 : ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => f z.1 * g z.2) z ∂(μ.prod μ) =
      ∫ t in a..b, f t * (G t - G a) := by
    rw [integral_prod _ h1, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have : ∀ s, {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => f z.1 * g z.2) (t, s) =
        (Iic t).indicator (fun s => f t * g s) s := by
      intro s; simp [indicator]
    simp only [this]
    rw [integral_indicator measurableSet_Iic, integral_const_mul, hμ,
      Measure.restrict_restrict measurableSet_Iic]
    have : Iic t ∩ Ioc a b = Ioc a t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', h, h'.trans ht.2⟩
    rw [this, hG t ⟨ht.1.le, ht.2⟩, intervalIntegral.integral_of_le ht.1.le]; ring
  have e2 : ∫ z, {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator (fun z => f z.1 * g z.2) z ∂(μ.prod μ) =
      ∫ t in a..b, (F t - F a) * g t := by
    rw [integral_prod_symm _ h2, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have : ∀ t, {z : ℝ × ℝ | z.2 ≤ z.1}ᶜ.indicator (fun z => f z.1 * g z.2) (t, s) =
        (Iio s).indicator (fun t => f t * g s) t := by
      intro t; simp [indicator]
    simp only [this]
    rw [integral_indicator measurableSet_Iio, integral_mul_const, hμ,
      Measure.restrict_restrict measurableSet_Iio]
    have : Iio s ∩ Ioc a b = Ioo a s := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', h, (h'.le).trans hs.2⟩
    rw [this, hF s ⟨hs.1.le, hs.2⟩, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    ring
  have e0 : ∫ z, f z.1 * g z.2 ∂(μ.prod μ) = (F b - F a) * (G b - G a) := by
    rw [integral_prod_mul, hF b ⟨hab, le_rfl⟩, hG b ⟨hab, le_rfl⟩, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    ring
  have cF : ContinuousOn F (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
    rw [uIcc_of_le hab] at this
    exact (this.const_add (F a)).congr fun t ht => hF t ht
  have cG : ContinuousOn G (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hab] at this
    exact (this.const_add (G a)).congr fun t ht => hG t ht
  have i1 : IntervalIntegrable (fun t => f t * (G t - G a)) volume a b :=
    hf.mul_continuousOn (by rw [uIcc_of_le hab]; exact cG.sub continuousOn_const)
  have i2 : IntervalIntegrable (fun t => (F t - F a) * g t) volume a b :=
    hg.continuousOn_mul (by rw [uIcc_of_le hab]; exact cF.sub continuousOn_const)
  have key : (F b - F a) * (G b - G a) = ∫ t in a..b, (f t * (G t - G a) + (F t - F a) * g t) := by
    rw [intervalIntegral.integral_add i1 i2, ← e1, ← e2, ← hsum, e0]
  have s : ∫ t in a..b, (f t * G t + F t * g t) =
      ∫ t in a..b, ((f t * (G t - G a) + (F t - F a) * g t) + (f t * G a + F a * g t)) := by
    congr 1; ext t; ring
  rw [s, intervalIntegral.integral_add (i1.add i2) ((hf.mul_const _).add (hg.const_mul _)), ← key,
    intervalIntegral.integral_add (hf.mul_const _) (hg.const_mul _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have := hF b ⟨hab, le_rfl⟩
  have := hG b ⟨hab, le_rfl⟩
  have h3 : ∫ s in a..b, f s = F b - F a := by linarith
  have h4 : ∫ s in a..b, g s = G b - G a := by linarith
  rw [h3, h4]; ring

end Part1

/-! ## 2. Upper bounds from a stored energy -/

section Part2
variable {ι : Type} {n : ℕ}

/-- `x` solves the equation of the single mode `p` on `[a,b]`. -/
def Piece (P : SwitchedSystem ι n) (p : ι) (u : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (a b : ℝ) : Prop :=
  ∀ i, IntervalIntegrable (fun s => (P.A p).mulVec (x s) i + u s * P.B p i) volume a b ∧
    ∀ t ∈ Icc a b, x t i = x a i + ∫ s in a..t, ((P.A p).mulVec (x s) i + u s * P.B p i)

theorem IsSolution.piece {P : SwitchedSystem ι n} {σ : ℝ → ι} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (h : IsSolution P σ u x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {p : ι}
    (hσ : ∀ t ∈ Ioo a b, σ t = p) : Piece P p u x a b := by
  intro i
  have hb := h b (ha.trans hab) i
  have iab : IntervalIntegrable (rhs P σ u x i) volume a b :=
    hb.1.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha)
  have ae : ∀ᵐ s ∂volume, s ≠ b := by simp [ae_iff]
  have cong : ∀ t ∈ Icc a b, ∀ᵐ s ∂volume, s ∈ uIoc a t →
      rhs P σ u x i s = (P.A p).mulVec (x s) i + u s * P.B p i := by
    intro t ht
    filter_upwards [ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    simp only [rhs, hσ s ⟨hst.1, lt_of_le_of_ne (hst.2.trans ht.2) hs⟩]
  refine ⟨iab.congr_ae ?_, fun t ht => ?_⟩
  · exact (ae_restrict_iff' measurableSet_uIoc).2 (cong b ⟨hab, le_rfl⟩)
  · rw [← intervalIntegral.integral_congr_ae (cong t ht)]
    have h0t := h t (ha.trans ht.1) i
    have h0a := h a ha i
    rw [h0t.2, h0a.2, intervalIntegral.integral_add_adjacent_intervals h0a.1
      (iab.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))]

theorem IsSolution.zero {P : SwitchedSystem ι n} {σ : ℝ → ι} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (h : IsSolution P σ u x) : x 0 = 0 := by
  ext i; simp [(h 0 le_rfl i).2]

theorem lint_split (f : ℝ → ℝ≥0∞) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    ∫⁻ s in Ioc 0 T, f s = (∫⁻ s in Ioc 0 a, f s) + ∫⁻ s in Ioc a T, f s := by
  rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ha haT]

theorem upper (P : SwitchedSystem ι n) {τ : ℝ} (V : (Fin n → ℝ) → ℝ≥0∞) (hV : V 0 = 0) (K : ℝ≥0∞)
    (hstep : ∀ p,
      (∀ u x a b, a ≤ b → MemLp u 2 (volume.restrict (Ioc a b)) → Piece P p u x a b →
        (∫⁻ s in Ioc a b, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2) + V (x b) ≤
          V (x a) + K * ∫⁻ s in Ioc a b, ‖u s‖ₑ ^ 2) ∨
      (P.C p = 0 ∧ ∀ u x a b, a ≤ b → Piece P p u x a b → (x a = 0 ∨ τ ≤ b - a) →
        V (x b) ≤ V (x a)))
    {σ : ℝ → ι} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ} (hσ : DwellSignal τ σ)
    (hu : MemLp u 2 (volume.restrict (Ioi 0))) (hx : IsSolution P σ u x) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ s in Ioc 0 T, ‖output P σ x s‖ₑ ^ 2 ≤ K * ∫⁻ s in Ioc 0 T, ‖u s‖ₑ ^ 2 := by
  obtain ⟨S, hfin, hdw, hconst⟩ := hσ
  suffices H : ∀ k : ℕ, ∀ T : ℝ, 0 ≤ T → (S ∩ Ioo 0 T).ncard = k →
      (∫⁻ s in Ioc 0 T, ‖output P σ x s‖ₑ ^ 2 ≤ K * ∫⁻ s in Ioc 0 T, ‖u s‖ₑ ^ 2) ∧
      (T ∈ S → (∫⁻ s in Ioc 0 T, ‖output P σ x s‖ₑ ^ 2) + V (x T) ≤
        K * ∫⁻ s in Ioc 0 T, ‖u s‖ₑ ^ 2) from (H _ T hT rfl).1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T hT hk
  rcases hT.eq_or_lt with rfl | hT
  · simp [hx.zero, hV]
  -- the last switching time before `T`
  obtain ⟨a, ha0, haT, hdis, hEa, hor⟩ : ∃ a, 0 ≤ a ∧ a < T ∧ Disjoint S (Ioo a T) ∧
      ((∫⁻ s in Ioc 0 a, ‖output P σ x s‖ₑ ^ 2) + V (x a) ≤ K * ∫⁻ s in Ioc 0 a, ‖u s‖ₑ ^ 2) ∧
      (x a = 0 ∨ (T ∈ S → τ ≤ T - a)) := by
    have fin : (S ∩ Ioo 0 T).Finite := (hfin T).subset fun s hs => ⟨hs.1, hs.2.1.le, hs.2.2.le⟩
    rcases (S ∩ Ioo 0 T).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, hT, disjoint_iff_inter_eq_empty.2 he, by simp [hx.zero, hV], Or.inl hx.zero⟩
    · obtain ⟨a, ⟨haS, ha⟩, hmax⟩ := exists_max_image _ id fin hne
      refine ⟨a, ha.1.le, ha.2, ?_, ?_, Or.inr fun hTS => hdw a haS T hTS ha.2⟩
      · rw [Set.disjoint_left]
        intro s hs hs'
        exact absurd (hmax s ⟨hs, ha.1.trans hs'.1, hs'.2⟩) (not_le.2 hs'.1)
      · refine (ih (S ∩ Ioo 0 a).ncard ?_ a ha.1.le rfl).2 haS
        rw [← hk]
        refine ncard_lt_ncard ⟨fun s hs => ⟨hs.1, hs.2.1, hs.2.2.trans ha.2⟩, fun h => ?_⟩ fin
        exact lt_irrefl a (h ⟨haS, ha⟩).2.2
  obtain ⟨p, hp⟩ := hconst a T ha0 haT hdis
  have pc := hx.piece ha0 haT.le hp
  have out : ∫⁻ s in Ioc a T, ‖output P σ x s‖ₑ ^ 2 = ∫⁻ s in Ioc a T, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [output, hp s hs]
  rw [lint_split _ ha0 haT.le, lint_split (fun s => ‖u s‖ₑ ^ 2) ha0 haT.le, out, mul_add]
  rcases hstep p with h | ⟨hC, h⟩
  · have h1 := h u x a T haT.le (hu.mono_measure (Measure.restrict_mono (fun s (hs : s ∈ Ioc a T) => ha0.trans_lt hs.1) le_rfl)) pc
    have h2 : (∫⁻ s in Ioc 0 a, ‖output P σ x s‖ₑ ^ 2) + (∫⁻ s in Ioc a T, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2) + V (x T)
        ≤ K * (∫⁻ s in Ioc 0 a, ‖u s‖ₑ ^ 2) + K * ∫⁻ s in Ioc a T, ‖u s‖ₑ ^ 2 :=
      calc _ = (∫⁻ s in Ioc 0 a, ‖output P σ x s‖ₑ ^ 2) +
                ((∫⁻ s in Ioc a T, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2) + V (x T)) := add_assoc _ _ _
        _ ≤ (∫⁻ s in Ioc 0 a, ‖output P σ x s‖ₑ ^ 2) + (V (x a) + K * ∫⁻ s in Ioc a T, ‖u s‖ₑ ^ 2) := by gcongr
        _ = ((∫⁻ s in Ioc 0 a, ‖output P σ x s‖ₑ ^ 2) + V (x a)) + K * ∫⁻ s in Ioc a T, ‖u s‖ₑ ^ 2 := (add_assoc _ _ _).symm
        _ ≤ _ := by gcongr
    exact ⟨le_self_add.trans h2, fun _ => h2⟩
  · have z : ∫⁻ s in Ioc a T, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2 = 0 := by simp [hC]
    rw [z, add_zero]
    refine ⟨le_self_add.trans (hEa.trans le_self_add), fun hTS => ?_⟩
    have := h u x a T haT.le pc (hor.imp id fun h => h hTS)
    exact (add_le_add le_rfl this).trans (hEa.trans le_self_add)

theorem lint_Ioi (f : ℝ → ℝ≥0∞) : ∫⁻ s in Ioi (0 : ℝ), f s = ⨆ k : ℕ, ∫⁻ s in Ioc (0 : ℝ) k, f s := by
  have : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (0 : ℝ) k := by
    ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun h => (exists_nat_ge s).imp fun k hk => ⟨h, hk⟩, fun ⟨k, h, _⟩ => h⟩
  rw [this, setLIntegral_iUnion_of_directed]
  exact Monotone.directed_le fun i j hij => Ioc_subset_Ioc_right (by exact_mod_cast hij)

theorem isGainBound_of_upper (P : SwitchedSystem ι n) {τ : ℝ} (V : (Fin n → ℝ) → ℝ≥0∞) (hV : V 0 = 0)
    (Γ : ℝ≥0∞)
    (hstep : ∀ p,
      (∀ u x a b, a ≤ b → MemLp u 2 (volume.restrict (Ioc a b)) → Piece P p u x a b →
        (∫⁻ s in Ioc a b, ‖P.C p ⬝ᵥ x s‖ₑ ^ 2) + V (x b) ≤
          V (x a) + Γ ^ 2 * ∫⁻ s in Ioc a b, ‖u s‖ₑ ^ 2) ∨
      (P.C p = 0 ∧ ∀ u x a b, a ≤ b → Piece P p u x a b → (x a = 0 ∨ τ ≤ b - a) →
        V (x b) ≤ V (x a))) : IsGainBound P τ Γ := by
  intro σ u x hσ hu hx
  rw [energy, lint_Ioi]
  refine iSup_le fun k => (upper P V hV _ hstep hσ hu hx (Nat.cast_nonneg k)).trans ?_
  unfold energy
  gcongr
  exact Ioc_subset_Ioi_self

end Part2

/-! ## 3. Flows of the modes and their energy balance -/

section Part3
theorem integrable_sq' {f : ℝ → ℝ} {μ : Measure ℝ} (h : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  simpa [← memLp_one_iff_integrable] using h.norm_rpow two_ne_zero ENNReal.ofNat_ne_top

theorem memLp_of_energy {f : ℝ → ℝ} {μ : Measure ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  simpa using h

theorem prim_cont {a b : ℝ} (hab : a ≤ b) {f F : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, f s) : ContinuousOn F (uIcc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  exact (this.const_add (F a)).congr fun t ht => hF t (by rwa [uIcc_of_le hab] at ht)

theorem exp_prim (a t : ℝ) : Real.exp t = Real.exp a + ∫ s in a..t, Real.exp s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
    (Real.continuous_exp.intervalIntegrable _ _)]
  ring

theorem decay_flow {a b : ℝ} (hab : a ≤ b) {y : ℝ → ℝ}
    (iy : IntervalIntegrable (fun s => -y s) volume a b)
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, -y s) :
    ∀ c ∈ Icc a b, Real.exp c * y c = Real.exp a * y a := by
  intro c hc
  have := prod_primitive hc.1 (F := Real.exp) (f := Real.exp) (G := y) (g := fun s => -y s)
    (Real.continuous_exp.intervalIntegrable _ _)
    (iy.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hc.1]; exact Icc_subset_Icc_right hc.2))
    (fun t _ => exp_prim a t) (fun t ht => hy t ⟨ht.1, ht.2.trans hc.2⟩)
  have z : ∫ t in a..c, (Real.exp t * y t + Real.exp t * -y t) = 0 := by
    simp
  linarith

theorem shear_flow {a b w : ℝ} (hab : a ≤ b) {y z : ℝ → ℝ}
    (iy : IntervalIntegrable (fun s => -y s) volume a b)
    (iz : IntervalIntegrable (fun s => -z s + w * y s) volume a b)
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, -y s)
    (hz : ∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, (-z s + w * y s)) :
    Real.exp (b - a) * y b = y a ∧ Real.exp (b - a) * z b = z a + w * (b - a) * y a := by
  have k := decay_flow hab iy hy
  have := prod_primitive hab (F := Real.exp) (f := Real.exp) (G := z) (g := fun s => -z s + w * y s)
    (Real.continuous_exp.intervalIntegrable _ _) iz (fun t _ => exp_prim a t) hz
  have e : ∫ t in a..b, (Real.exp t * z t + Real.exp t * (-z t + w * y t)) =
      ∫ _t in a..b, w * (Real.exp a * y a) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [← k t ht]; ring
  rw [e, intervalIntegral.integral_const, smul_eq_mul] at this
  have h1 := k b ⟨hab, le_rfl⟩
  have hs : Real.exp (b - a) = Real.exp b / Real.exp a := Real.exp_sub b a
  have hp := Real.exp_pos a
  rw [hs]
  constructor
  · field_simp; linarith
  · field_simp; linarith

theorem lint_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable (fun s => f s ^ 2) volume a b) :
    ∫⁻ s in Ioc a b, ‖f s‖ₑ ^ 2 = ENNReal.ofReal (∫ s in a..b, f s ^ 2) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf) (ae_of_all _ fun s => sq_nonneg _)]
  refine lintegral_congr fun s => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Energy balance for `y' = -y + u`. -/
theorem driven_energy {a b : ℝ} (hab : a ≤ b) {y u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioc a b)))
    (iy : IntervalIntegrable (fun s => -y s + u s) volume a b)
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (-y s + u s)) (α κ : ℝ)
    (h : ∀ p q : ℝ, α * (2 * p * (-p + q)) + κ * p ^ 2 ≤ q ^ 2) :
    IntervalIntegrable (fun s => y s ^ 2) volume a b ∧ IntervalIntegrable (fun s => u s ^ 2) volume a b ∧
    κ * (∫ s in a..b, y s ^ 2) + α * y b ^ 2 ≤ α * y a ^ 2 + ∫ s in a..b, u s ^ 2 := by
  have cy := prim_cont hab iy hy
  have i1 : IntervalIntegrable (fun s => y s ^ 2) volume a b := (cy.pow 2).intervalIntegrable
  have i2 : IntervalIntegrable (fun s => u s ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrable_sq' hu)
  refine ⟨i1, i2, ?_⟩
  have key := prod_primitive hab iy iy hy hy
  have i3 : IntervalIntegrable (fun s => (-y s + u s) * y s + y s * (-y s + u s)) volume a b :=
    (iy.mul_continuousOn cy).add (iy.continuousOn_mul cy)
  have m := intervalIntegral.integral_mono_on hab ((i3.const_mul α).add (i1.const_mul κ)) i2
    (fun s _ => by have := h (y s) (u s); nlinarith)
  rw [intervalIntegral.integral_add (i3.const_mul α) (i1.const_mul κ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← key] at m
  nlinarith

/-- Energy balance for `z' = -z`. -/
theorem decay_energy {a b : ℝ} (hab : a ≤ b) {z : ℝ → ℝ}
    (iz : IntervalIntegrable (fun s => -z s) volume a b)
    (hz : ∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, -z s) :
    IntervalIntegrable (fun s => z s ^ 2) volume a b ∧
    2 * (∫ s in a..b, z s ^ 2) + z b ^ 2 = z a ^ 2 := by
  have cz := prim_cont hab iz hz
  have key := prod_primitive hab iz iz hz hz
  have : ∫ t in a..b, (-z t * z t + z t * -z t) = -2 * ∫ t in a..b, z t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  refine ⟨(cz.pow 2).intervalIntegrable, ?_⟩
  rw [this] at key; nlinarith

/-- The algebra behind the contraction test for a shear. -/
theorem shear_contract {E w q z : ℝ} (hE : 1 ≤ E) (hw : 0 ≤ w) (h : w * E ≤ E ^ 2 - 1) :
    (z + w * q) ^ 2 + q ^ 2 ≤ E ^ 2 * (q ^ 2 + z ^ 2) := by
  have hE0 : 0 < E := by linarith
  -- first the critical slope `w₀ = E - 1/E`
  have h1 : w ≤ E - 1 / E := by
    rw [le_sub_iff_add_le, ← sub_nonneg]
    have : E - (w + 1 / E) = (E ^ 2 - 1 - w * E) / E := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hE0.le
  set v := E - 1 / E with hv
  have hvE : v * E = E ^ 2 - 1 := by rw [hv]; field_simp
  have hv0 : 0 ≤ v := hw.trans h1
  have h2 : E * ((E ^ 2 - 1) * (q ^ 2 + z ^ 2) - 2 * v * |q * z| - v ^ 2 * q ^ 2) = v * (|q| - E * |z|) ^ 2 := by
    have hq : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
    have hz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [abs_mul, hq, hz, ← hvE]
    have : v * E * E - v ^ 2 * E = v := by
      have : v * E * E - v ^ 2 * E = v * (E ^ 2 - v * E) := by ring
      rw [this, hvE]; ring
    linear_combination |q| ^ 2 * this
  have h3 : 0 ≤ (E ^ 2 - 1) * (q ^ 2 + z ^ 2) - 2 * v * |q * z| - v ^ 2 * q ^ 2 := by
    have : 0 ≤ E * ((E ^ 2 - 1) * (q ^ 2 + z ^ 2) - 2 * v * |q * z| - v ^ 2 * q ^ 2) := by
      rw [h2]; positivity
    exact nonneg_of_mul_nonneg_right this hE0
  have h4 : 2 * w * (q * z) ≤ 2 * v * |q * z| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h5 : w ^ 2 * q ^ 2 ≤ v ^ 2 * q ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg q); exact pow_le_pow_left₀ hw h1 2
  nlinarith

end Part3

/-! ## 4. The two systems: upper bounds -/

section Part4
/-- The two-mode planar system with gain `τ / sinh τ`. -/
def twoSys : SwitchedSystem (Fin 2) 2 where
  A := ![!![-1, 0; 0, -1], !![-1, 0; 4, -1]]
  B := ![![1, 0], ![0, 0]]
  C := ![![0, 1], ![0, 0]]

/-- The three-mode planar system whose gain jumps at the dwell time `T`. -/
noncomputable def jumpSys (T : ℝ) : SwitchedSystem (Fin 3) 2 where
  A := ![!![-1, 0; 0, -1], !![-1, 2 * Real.sinh T / T; 0, -1], !![-1, 0; 2 * Real.sinh T / T, -1]]
  B := ![![1, 0], ![0, 0], ![0, 0]]
  C := ![![1, 0], ![0, 0], ![0, 0]]

theorem hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : HasDerivAt (fun x => (Real.exp x - Real.exp (-x)) / 2) ((Real.exp x - Real.exp (-x) * -1) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have e : (fun x => (Real.exp x - Real.exp (-x)) / 2) = Real.sinh := by ext y; rw [Real.sinh_eq]
  rw [e] at h; convert h using 1; rw [Real.cosh_eq]; ring

theorem hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : HasDerivAt (fun x => (Real.exp x + Real.exp (-x)) / 2) ((Real.exp x + Real.exp (-x) * -1) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have e : (fun x => (Real.exp x + Real.exp (-x)) / 2) = Real.cosh := by ext y; rw [Real.cosh_eq]
  rw [e] at h; convert h using 1; rw [Real.sinh_eq]; ring

theorem sinh_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.2 (by linarith)
  linarith

theorem sinh_convex : StrictConvexOn ℝ (Ici 0) Real.sinh := by
  have d1 : deriv Real.sinh = Real.cosh := funext fun x => (hasDerivAt_sinh' x).deriv
  have d2 : deriv Real.cosh = Real.sinh := funext fun x => (hasDerivAt_cosh' x).deriv
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
    (fun x _ => (hasDerivAt_sinh' x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, d1, d2]
  exact sinh_pos' hx

/-- `sinh t / t` is strictly increasing. -/
theorem sinh_ratio {s t : ℝ} (hs : 0 < s) (hst : s < t) : t * Real.sinh s < s * Real.sinh t := by
  have ht : 0 < t := hs.trans hst
  have hs1 : 0 < 1 - s / t := by rw [sub_pos, div_lt_one ht]; exact hst
  have hs2 : 0 < s / t := by positivity
  have := sinh_convex.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht.ne hs1 hs2 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at this
  rw [div_mul_cancel₀ _ ht.ne'] at this
  calc t * Real.sinh s < t * (s / t * Real.sinh t) := by gcongr
    _ = s * Real.sinh t := by field_simp

theorem sinh_ratio_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : t * Real.sinh s ≤ s * Real.sinh t := by
  rcases hst.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (sinh_ratio hs h).le

theorem two_sinh_mul_exp (t : ℝ) : 2 * Real.sinh t * Real.exp t = Real.exp t ^ 2 - 1 := by
  rw [Real.sinh_eq]
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  linear_combination -this

theorem two_bound {τ Γ : ℝ} (hτ : 0 ≤ τ) (hΓ : 0 < Γ) (h : ∀ t, τ ≤ t → t ≤ Γ * Real.sinh t) :
    IsGainBound twoSys τ (ENNReal.ofReal Γ) := by
  refine isGainBound_of_upper _ (fun x => ENNReal.ofReal (2 * Γ ^ 2 * x 0 ^ 2 + x 1 ^ 2 / 2)) (by simp) _
    fun p => ?_
  fin_cases p
  · left
    intro u x a b hab hu hp
    have h0 := hp 0
    have h1 := hp 1
    simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -intervalIntegral.integral_neg] at h0 h1
    obtain ⟨-, i2, e0⟩ := driven_energy hab hu h0.1 (fun t ht => h0.2 t ht.1 ht.2) 2 0
      (fun p q => by nlinarith [sq_nonneg (2 * p - q)])
    obtain ⟨i1, e1⟩ := decay_energy hab h1.1 (fun t ht => h1.2 t ht.1 ht.2)
    simp only [twoSys, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add]
    rw [lint_sq hab i1, lint_sq hab i2, ← ENNReal.ofReal_pow hΓ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left e0 (sq_nonneg Γ)]
  · right
    refine ⟨by ext i; fin_cases i <;> simp [twoSys], fun u x a b hab hp hor => ?_⟩
    have h0 := hp 0
    have h1 := hp 1
    simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -intervalIntegral.integral_neg] at h0 h1
    have h1' : IntervalIntegrable (fun s => -x s 1 + 4 * x s 0) volume a b ∧
        ∀ t ∈ Icc a b, x t 1 = x a 1 + ∫ s in a..t, (-x s 1 + 4 * x s 0) := by
      simp only [add_comm (-x _ 1)]; exact ⟨h1.1, fun t ht => h1.2 t ht.1 ht.2⟩
    obtain ⟨ey, ez⟩ := shear_flow hab h0.1 h1'.1 (fun t ht => h0.2 t ht.1 ht.2) h1'.2
    apply ENNReal.ofReal_le_ofReal
    set E := Real.exp (b - a) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
    have goal : E ^ 2 * (4 * Γ ^ 2 * x b 0 ^ 2 + x b 1 ^ 2) ≤ E ^ 2 * (4 * Γ ^ 2 * x a 0 ^ 2 + x a 1 ^ 2) := by
      rcases hor with h | hge
      · have z0 : x a 0 = 0 := by rw [h]; rfl
        have z1 : x a 1 = 0 := by rw [h]; rfl
        rw [z0] at ey ez; rw [z1] at ez
        have : E ^ 2 * (4 * Γ ^ 2 * x b 0 ^ 2 + x b 1 ^ 2) = 4 * Γ ^ 2 * (E * x b 0) ^ 2 + (E * x b 1) ^ 2 := by ring
        rw [this, ey, ez, z0, z1]; simp
      · have hw : 2 * (b - a) / Γ * E ≤ E ^ 2 - 1 := by
          rw [hE, ← two_sinh_mul_exp, ← hE]
          have := h (b - a) hge
          have : 2 * (b - a) / Γ ≤ 2 * Real.sinh (b - a) := by
            rw [div_le_iff₀ hΓ]; linarith
          gcongr
        have := shear_contract (q := 2 * Γ * x a 0) (z := x a 1) hE1
          (div_nonneg (by linarith) hΓ.le) hw
        have e : 2 * (b - a) / Γ * (2 * Γ * x a 0) = 4 * (b - a) * x a 0 := by field_simp; ring
        rw [e, ← ez] at this
        calc E ^ 2 * (4 * Γ ^ 2 * x b 0 ^ 2 + x b 1 ^ 2) = (E * x b 1) ^ 2 + (2 * Γ * (E * x b 0)) ^ 2 := by ring
          _ ≤ E ^ 2 * ((2 * Γ * x a 0) ^ 2 + x a 1 ^ 2) := by rw [ey]; exact this
          _ = _ := by ring
    have := le_of_mul_le_mul_left goal (by positivity)
    linarith

theorem jump_bound {T τ : ℝ} (hT : 0 < T) (hτ : T ≤ τ) : IsGainBound (jumpSys T) τ 1 := by
  have hκ : 0 < 2 * Real.sinh T / T := div_pos (by linarith [sinh_pos' hT]) hT
  -- contraction of either shear
  have contr : ∀ t p q p' q' : ℝ, 0 ≤ t → ((p = 0 ∧ q = 0) ∨ τ ≤ t) → Real.exp t * p' = p →
      Real.exp t * q' = q + 2 * Real.sinh T / T * t * p → p' ^ 2 + q' ^ 2 ≤ p ^ 2 + q ^ 2 := by
    intro t p q p' q' ht hor hp hq
    have hE1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have : (Real.exp t) ^ 2 * (p' ^ 2 + q' ^ 2) ≤ (Real.exp t) ^ 2 * (p ^ 2 + q ^ 2) := by
      have e : (Real.exp t) ^ 2 * (p' ^ 2 + q' ^ 2) = (Real.exp t * q') ^ 2 + (Real.exp t * p') ^ 2 := by ring
      rw [e, hp, hq]
      rcases hor with ⟨rfl, rfl⟩ | h
      · simp
      · apply shear_contract hE1 (by positivity)
        rw [← two_sinh_mul_exp]
        have h1 := sinh_ratio_le hT (hτ.trans h)
        have : 2 * Real.sinh T / T * t ≤ 2 * Real.sinh t := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hT]; linarith
        gcongr
    exact le_of_mul_le_mul_left this (by positivity)
  refine isGainBound_of_upper _ (fun x => ENNReal.ofReal (x 0 ^ 2 + x 1 ^ 2)) (by simp) _ fun p => ?_
  fin_cases p
  · left
    intro u x a b hab hu hp
    have h0 := hp 0
    have h1 := hp 1
    simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -intervalIntegral.integral_neg] at h0 h1
    obtain ⟨i1, i2, e0⟩ := driven_energy hab hu h0.1 (fun t ht => h0.2 t ht.1 ht.2) 1 1
      (fun p q => by nlinarith [sq_nonneg (p - q)])
    obtain ⟨-, e1⟩ := decay_energy hab h1.1 (fun t ht => h1.2 t ht.1 ht.2)
    have n1 : 0 ≤ ∫ s in a..b, x s 1 ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    simp only [jumpSys, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_one,
      zero_mul, one_mul, add_zero, one_pow]
    rw [lint_sq hab i1, lint_sq hab i2,
      ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  · right
    refine ⟨by ext i; fin_cases i <;> simp [jumpSys], fun u x a b hab hp hor => ?_⟩
    have h0 := hp 0
    have h1 := hp 1
    simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -intervalIntegral.integral_neg] at h0 h1
    obtain ⟨ey, ez⟩ := shear_flow hab h1.1 h0.1 (fun t ht => h1.2 t ht.1 ht.2) (fun t ht => h0.2 t ht.1 ht.2)
    apply ENNReal.ofReal_le_ofReal
    have := contr (b - a) _ _ _ _ (by linarith) (hor.imp (fun h => by rw [h]; exact ⟨rfl, rfl⟩) id) ey ez
    linarith
  · right
    refine ⟨by ext i; fin_cases i <;> simp [jumpSys], fun u x a b hab hp hor => ?_⟩
    have h0 := hp 0
    have h1 := hp 1
    simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -intervalIntegral.integral_neg] at h0 h1
    have h1' : IntervalIntegrable (fun s => -x s 1 + 2 * Real.sinh T / T * x s 0) volume a b ∧
        ∀ t ∈ Icc a b, x t 1 = x a 1 + ∫ s in a..t, (-x s 1 + 2 * Real.sinh T / T * x s 0) := by
      simp only [add_comm (-x _ 1)]; exact ⟨h1.1, fun t ht => h1.2 t ht.1 ht.2⟩
    obtain ⟨ey, ez⟩ := shear_flow hab h0.1 h1'.1 (fun t ht => h0.2 t ht.1 ht.2) h1'.2
    apply ENNReal.ofReal_le_ofReal
    exact contr (b - a) _ _ _ _ (by linarith) (hor.imp (fun h => by rw [h]; exact ⟨rfl, rfl⟩) id) ey ez

end Part4

/-! ## 5. Lower bounds from periodic signals -/

section Part5
variable {ι : Type} {n : ℕ}

/-- index of the segment of length `h` that contains `t` -/
noncomputable def seg (h t : ℝ) : ℕ := ⌊t / h⌋₊

/-- glue local functions on consecutive segments of length `h` -/
noncomputable def glue {α : Type} (h : ℝ) (f : ℕ → ℝ → α) (t : ℝ) : α := f (seg h t) (t - seg h t * h)

theorem seg_eq {h : ℝ} (hh : 0 < h) {k : ℕ} {t : ℝ} (h1 : k * h ≤ t) (h2 : t < (k + 1) * h) :
    seg h t = k := by
  have ht : 0 ≤ t / h := div_nonneg ((by positivity : (0:ℝ) ≤ k * h).trans h1) hh.le
  exact (Nat.floor_eq_iff ht).2 ⟨(le_div_iff₀ hh).2 h1, (div_lt_iff₀ hh).2 h2⟩

theorem seg_spec {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    (seg h t : ℝ) * h ≤ t ∧ t < ((seg h t : ℝ) + 1) * h :=
  ⟨(le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht hh.le)), (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)⟩

theorem glue_eq {α : Type} {h : ℝ} (hh : 0 < h) (f : ℕ → ℝ → α) {k : ℕ} {t : ℝ} (h1 : k * h ≤ t)
    (h2 : t < (k + 1) * h) : glue h f t = f k (t - k * h) := by
  simp only [glue, seg_eq hh h1 h2]

theorem dwell_glue {h τ : ℝ} (hh : 0 < h) (hτ : τ ≤ h) (m : ℕ → ι) :
    DwellSignal τ (glue h fun k _ => m k) := by
  refine ⟨range fun k : ℕ => (k : ℝ) * h, fun T => ?_, ?_, ?_⟩
  · refine ((finite_Iic ⌊T / h⌋₊).image fun k : ℕ => (k : ℝ) * h).subset ?_
    rintro _ ⟨⟨k, rfl⟩, -, hk⟩
    exact ⟨k, Nat.le_floor ((le_div_iff₀ hh).2 hk), rfl⟩
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
    have hjk' : (j : ℝ) < k := lt_of_mul_lt_mul_right hjk hh.le
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk'
    simp only; nlinarith
  · intro a b ha hab hdis
    obtain ⟨h1, h2⟩ := seg_spec hh ha
    refine ⟨m (seg h a), fun t ht => ?_⟩
    refine glue_eq hh _ (h1.trans ht.1.le) (lt_of_not_ge fun hge => ?_)
    refine Set.disjoint_left.1 hdis ⟨seg h a + 1, rfl⟩ ⟨?_, ?_⟩
    · push_cast; exact h2
    · push_cast; exact hge.trans_lt ht.2

theorem glue_primitive {h : ℝ} (hh : 0 < h) {F D : ℕ → ℝ → ℝ} (hD : ∀ k, Continuous (D k))
    (hF : ∀ k s, HasDerivAt (F k) (D k s) s) (h0 : F 0 0 = 0) (hg : ∀ k, F k h = F (k + 1) 0) :
    ∀ t, 0 ≤ t → IntervalIntegrable (glue h D) volume 0 t ∧ glue h F t = ∫ s in (0 : ℝ)..t, glue h D s := by
  have loc : ∀ (k : ℕ) (t : ℝ), k * h ≤ t → t ≤ (k + 1) * h →
      IntervalIntegrable (glue h D) volume (k * h) t ∧
      ∫ s in (k * h : ℝ)..t, glue h D s = F k (t - k * h) - F k 0 := by
    intro k t h1 h2
    have ae : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff]
    have cong : ∀ᵐ s ∂volume, s ∈ uIoc (k * h) t → D k (s - k * h) = glue h D s := by
      filter_upwards [ae] with s hs hst
      rw [uIoc_of_le h1] at hst
      exact (glue_eq hh D hst.1.le ((lt_of_le_of_ne hst.2 hs).trans_le h2)).symm
    have cD : Continuous fun s => D k (s - k * h) := (hD k).comp (continuous_id.sub continuous_const)
    refine ⟨(cD.intervalIntegrable _ _).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 cong), ?_⟩
    rw [← intervalIntegral.integral_congr_ae cong,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F k (s - k * h))
        (fun s _ => (hF k (s - k * h)).comp_sub_const s (k * h)) (cD.intervalIntegrable _ _)]
    simp
  have main : ∀ (k : ℕ) (t : ℝ), k * h ≤ t → t ≤ (k + 1) * h →
      IntervalIntegrable (glue h D) volume 0 t ∧ F k (t - k * h) = ∫ s in (0 : ℝ)..t, glue h D s := by
    intro k
    induction k with
    | zero =>
      intro t h1 h2
      have := loc 0 t h1 h2
      simp only [Nat.cast_zero, zero_mul, h0, sub_zero] at this ⊢
      exact ⟨this.1, this.2.symm⟩
    | succ k ih =>
      intro t h1 h2
      have a := ih ((k + 1) * h) (by nlinarith) le_rfl
      have b := loc (k + 1) t h1 h2
      push_cast at b h1 h2 ⊢
      refine ⟨a.1.trans b.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals a.1 b.1, b.2, ← a.2, ← hg k]
      have : ((k : ℝ) + 1) * h - k * h = h := by ring
      rw [this]; ring
  intro t ht
  obtain ⟨h1, h2⟩ := seg_spec hh ht
  exact main (seg h t) t h1 h2.le

theorem glue_solution (P : SwitchedSystem ι n) {h : ℝ} (hh : 0 < h) (m : ℕ → ι)
    (X : ℕ → ℝ → Fin n → ℝ) (U : ℕ → ℝ → ℝ) (hU : ∀ k, Continuous (U k))
    (hX : ∀ k s i, HasDerivAt (fun s => X k s i) ((P.A (m k)).mulVec (X k s) i + U k s * P.B (m k) i) s)
    (h0 : X 0 0 = 0) (hg : ∀ k, X k h = X (k + 1) 0) :
    IsSolution P (glue h fun k _ => m k) (glue h U) (glue h X) := by
  intro t ht i
  have cX : ∀ k j, Continuous fun s => X k s j := fun k j =>
    continuous_iff_continuousAt.2 fun s => (hX k s j).continuousAt
  exact glue_primitive hh (F := fun k s => X k s i)
    (D := fun k s => (P.A (m k)).mulVec (X k s) i + U k s * P.B (m k) i)
    (fun k => by
      have h1 : Continuous fun s => (P.A (m k)).mulVec (X k s) i := by
        change Continuous fun s => ∑ j, P.A (m k) i j * X k s j
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (cX k j)
      have h2 := hU k
      fun_prop)
    (fun k s => hX k s i) (by simp [h0]) (fun k => by simp only [hg k]) t ht

theorem energy_glue {h : ℝ} (hh : 0 < h) {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) (N : ℕ) :
    ∫⁻ s in Ioc 0 (N * h), ‖glue h f s‖ₑ ^ 2 =
      ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..h, f k s ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have le1 : (N : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    rw [lint_split _ (by positivity) le1, ih, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _)
        (intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _)]
    congr 1
    have c : Continuous fun s => f N (s - N * h) := (hf N).comp (continuous_id.sub continuous_const)
    have e : ∫⁻ s in Ioc ((N : ℝ) * h) (((N + 1 : ℕ) : ℝ) * h), ‖glue h f s‖ₑ ^ 2 =
        ∫⁻ s in Ioc ((N : ℝ) * h) (((N + 1 : ℕ) : ℝ) * h), ‖f N (s - N * h)‖ₑ ^ 2 := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have := hs.2; push_cast at this
      simp only [glue_eq hh f hs.1.le this]
    rw [e, lint_sq le1 ((c.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right (fun s => f N s ^ 2)]
    congr 2
    · ring
    · push_cast; ring

theorem glue_measurable {h : ℝ} (hh : 0 < h) {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) : Measurable (glue h f) := by
  have hs : Measurable (seg h) :=
    Monotone.measurable fun a b hab => Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le)
  have h1 : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun k => (hf k).measurable
  exact h1.comp (hs.prodMk (measurable_id.sub ((measurable_from_nat.comp hs).mul_const h)))

theorem lower_all (P : SwitchedSystem ι n) {h τ : ℝ} (hh : 0 < h) (hτ : τ ≤ h) {γ : ℝ≥0∞}
    (hγ : IsGainBound P τ γ) (N : ℕ) (m : ℕ → ι)
    (X : ℕ → ℝ → Fin n → ℝ) (U : ℕ → ℝ → ℝ) (hU : ∀ k, Continuous (U k)) (hUN : ∀ k, N ≤ k → U k = 0)
    (hX : ∀ k s i, HasDerivAt (fun s => X k s i) ((P.A (m k)).mulVec (X k s) i + U k s * P.B (m k) i) s)
    (h0 : X 0 0 = 0) (hg : ∀ k, X k h = X (k + 1) 0) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..h, (P.C (m k) ⬝ᵥ X k s) ^ 2) ≤
      γ ^ 2 * ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..h, U k s ^ 2) := by
  have cX : ∀ k j, Continuous fun s => X k s j := fun k j =>
    continuous_iff_continuousAt.2 fun s => (hX k s j).continuousAt
  have eU : ∫⁻ s in Ioi 0, ‖glue h U s‖ₑ ^ 2 ≤
      ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..h, U k s ^ 2) := by
    rw [lint_Ioi]
    refine iSup_le fun k => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge ((k : ℝ) / h)
    have hM' : (k : ℝ) ≤ M * h := (div_le_iff₀ hh).1 hM
    calc ∫⁻ s in Ioc (0 : ℝ) k, ‖glue h U s‖ₑ ^ 2 ≤ ∫⁻ s in Ioc (0 : ℝ) (M * h), ‖glue h U s‖ₑ ^ 2 :=
          lintegral_mono_set (Ioc_subset_Ioc_right hM')
      _ = _ := energy_glue hh hU M
      _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
    rcases le_total M N with h' | h'
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h')
        fun _ _ _ => intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _
    · refine (Finset.sum_subset (Finset.range_mono h') fun k _ hk => ?_).ge
      simp [hUN k (by simpa using hk)]
  have mem : MemLp (glue h U) 2 (volume.restrict (Ioi 0)) := by
    exact memLp_of_energy (glue_measurable hh hU).aestronglyMeasurable (eU.trans_lt ENNReal.ofReal_lt_top)
  have main := hγ _ _ _ (dwell_glue hh hτ m) mem (glue_solution P hh m X U hU hX h0 hg)
  have main2 : ∫⁻ s in Ioi (0 : ℝ), ‖glue h (fun k s => P.C (m k) ⬝ᵥ X k s) s‖ₑ ^ 2 ≤
      γ ^ 2 * ∫⁻ s in Ioi (0 : ℝ), ‖glue h U s‖ₑ ^ 2 := main
  have cO : ∀ k, Continuous fun s => P.C (m k) ⬝ᵥ X k s := fun k => by
    change Continuous fun s => ∑ j, P.C (m k) j * X k s j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (cX k j)
  rw [← energy_glue hh cO N]
  calc _ ≤ ∫⁻ s in Ioi 0, ‖glue h (fun k s => P.C (m k) ⬝ᵥ X k s) s‖ₑ ^ 2 :=
        lintegral_mono_set Ioc_subset_Ioi_self
    _ ≤ _ := main2.trans (by gcongr)

/-- The same with data for finitely many segments; afterwards the system rests in a mode with `A = -1`. -/
theorem lower (P : SwitchedSystem ι n) {h τ : ℝ} (hh : 0 < h) (hτ : τ ≤ h) {γ : ℝ≥0∞}
    (hγ : IsGainBound P τ γ) (p₀ : ι) (hp₀ : ∀ v, (P.A p₀).mulVec v = -v) (L : ℕ) (m : ℕ → ι)
    (X : ℕ → ℝ → Fin n → ℝ) (U : ℕ → ℝ → ℝ) (hU : ∀ k < L + 1, Continuous (U k))
    (hX : ∀ k < L + 1, ∀ s i, HasDerivAt (fun s => X k s i)
      ((P.A (m k)).mulVec (X k s) i + U k s * P.B (m k) i) s)
    (h0 : X 0 0 = 0) (hg : ∀ k < L, X k h = X (k + 1) 0) :
    ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), ∫ s in (0 : ℝ)..h, (P.C (m k) ⬝ᵥ X k s) ^ 2) ≤
      γ ^ 2 * ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), ∫ s in (0 : ℝ)..h, U k s ^ 2) := by
  let m' : ℕ → ι := fun k => if k < L + 1 then m k else p₀
  let U' : ℕ → ℝ → ℝ := fun k => if k < L + 1 then U k else 0
  let X' : ℕ → ℝ → Fin n → ℝ := fun k => if k < L + 1 then X k else
    fun s i => Real.exp (-(((k : ℝ) - (L + 1)) * h + s)) * X L h i
  have := lower_all P hh hτ hγ (L + 1) m' X' U' ?_ ?_ ?_ ?_ ?_
  · have e1 : ∀ k ∈ Finset.range (L + 1), ∫ s in (0 : ℝ)..h, (P.C (m' k) ⬝ᵥ X' k s) ^ 2 =
        ∫ s in (0 : ℝ)..h, (P.C (m k) ⬝ᵥ X k s) ^ 2 := fun k hk => by
      simp only [m', X', ite_eq_left (Finset.mem_range.1 hk)]
    have e2 : ∀ k ∈ Finset.range (L + 1), ∫ s in (0 : ℝ)..h, U' k s ^ 2 = ∫ s in (0 : ℝ)..h, U k s ^ 2 :=
      fun k hk => by simp only [U', ite_eq_left (Finset.mem_range.1 hk)]
    rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at this
  · intro k
    by_cases hk : k < L + 1
    · simpa only [U', ite_eq_left hk] using hU k hk
    · simp only [U', ite_eq_right hk]; exact continuous_const
  · intro k hk
    simp only [U', ite_eq_right (not_lt.2 hk)]
  · intro k s i
    by_cases hk : k < L + 1
    · simpa only [U', X', m', ite_eq_left hk] using hX k hk s i
    · simp only [U', X', m', ite_eq_right hk, hp₀, Pi.neg_apply, Pi.zero_apply, zero_mul, add_zero]
      have h1 : HasDerivAt (fun s : ℝ => -(((k : ℝ) - (L + 1)) * h + s)) (-1) s :=
        ((hasDerivAt_id s).const_add _).neg
      convert (h1.exp).mul_const (X L h i) using 1; ring
  · simp only [X', ite_eq_left (Nat.succ_pos L), h0]
  · intro k
    by_cases hk : k < L + 1
    · by_cases hk1 : k < L
      · simp only [X', ite_eq_left hk, ite_eq_left (Nat.succ_lt_succ hk1), hg k hk1]
      · have : k = L := by omega
        subst this
        simp only [X', ite_eq_left hk, ite_eq_right (lt_irrefl _)]
        ext i; simp
    · have hk1 : ¬ k + 1 < L + 1 := by omega
      simp only [X', ite_eq_right hk, ite_eq_right hk1]
      ext i; congr 2; push_cast; ring

/-- From arbitrarily many equal cycles to a bound on the gain. -/
theorem ratio {γ : ℝ≥0∞} {c₀ c K : ℝ} (h0 : 0 ≤ c₀) (hc : 0 < c) (_hK : 0 ≤ K)
    (h : ∀ M : ℕ, ENNReal.ofReal (M * (K ^ 2 * c)) ≤ γ ^ 2 * ENNReal.ofReal (c₀ + M * c)) :
    ENNReal.ofReal K ≤ γ := by
  rcases eq_or_ne γ ⊤ with rfl | hγ
  · exact le_top
  obtain ⟨g, hg, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ γ = ENNReal.ofReal g :=
    ⟨γ.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hγ).symm⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  have h' : ∀ M : ℕ, (M : ℝ) * (K ^ 2 * c) ≤ g ^ 2 * (c₀ + M * c) := fun M => by
    have := h M
    rw [← ENNReal.ofReal_pow hg, ← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hd : 0 < c * (K ^ 2 - g ^ 2) := mul_pos hc (by nlinarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (g ^ 2 * c₀ / (c * (K ^ 2 - g ^ 2)))
  rw [div_lt_iff₀ hd] at hM
  have := h' M
  nlinarith

end Part5

/-! ## 6. The two-mode system: lower bound -/

section Part6
theorem d_lin (a b s : ℝ) : HasDerivAt (fun s => a + b * s) b s := by
  simpa using ((hasDerivAt_id s).const_mul b).const_add a
theorem d_exp (c s : ℝ) : HasDerivAt (fun s => c * Real.exp (-s)) (-(c * Real.exp (-s))) s := by
  convert ((hasDerivAt_neg s).exp).const_mul c using 1; ring
theorem d_grow (c s : ℝ) : HasDerivAt (fun s => c * Real.exp s) (c * Real.exp s) s :=
  (Real.hasDerivAt_exp s).const_mul c
theorem d_shear (a b s : ℝ) : HasDerivAt (fun s => Real.exp (-s) * (a + b * s))
    (-(Real.exp (-s) * (a + b * s)) + b * Real.exp (-s)) s := by
  convert ((hasDerivAt_neg s).exp).mul (d_lin a b s) using 1; ring

theorem int_grow (h c : ℝ) : ∫ s in (0 : ℝ)..h, (2 * (c * Real.exp s)) ^ 2 =
    2 * c ^ 2 * (Real.exp h ^ 2 - 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => 2 * (c * Real.exp s) ^ 2)
    (fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp; ring
  · convert ((d_grow c s).pow 2).const_mul 2 using 1; push_cast; ring

theorem int_decay (h c : ℝ) : ∫ s in (0 : ℝ)..h, (c * Real.exp (-s)) ^ 2 =
    c ^ 2 * (1 - Real.exp (-h) ^ 2) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -(c * Real.exp (-s)) ^ 2 / 2)
    (fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp; ring
  · convert (((d_exp c s).pow 2).neg).div_const 2 using 1; push_cast; ring

/-! ### The worst signal for the two-mode system -/

noncomputable def Xt (h Γ p q : ℝ) : ℕ → ℝ → Fin 2 → ℝ
  | 0, s => ![0 + p / h * s, 0]
  | 1, s => ![p * Real.exp (-s), Real.exp (-s) * (0 + 4 * p * s)]
  | 2, s => ![q + (1 - q) / h * s, 2 * Γ * Real.exp (-s)]
  | k + 3, s => if k % 2 = 0 then ![1 * Real.exp (-s), Real.exp (-s) * (2 * Γ * Real.exp (-h) + 4 * s)]
      else ![Real.exp (-h) * Real.exp s, 2 * Γ * Real.exp (-s)]

noncomputable def Ut (h p q : ℝ) : ℕ → ℝ → ℝ
  | 0, s => p / h + (0 + p / h * s)
  | 1, _ => 0
  | 2, s => (1 - q) / h + (q + (1 - q) / h * s)
  | k + 3, s => if k % 2 = 0 then 0 else 2 * (Real.exp (-h) * Real.exp s)

def mt : ℕ → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | k + 3 => if k % 2 = 0 then 1 else 0

theorem two_lower {h : ℝ} (hh : 0 < h) {γ : ℝ≥0∞} (hγ : IsGainBound twoSys h γ) :
    ENNReal.ofReal (h / Real.sinh h) ≤ γ := by
  have hs := sinh_pos' hh
  set Γ := h / Real.sinh h with hΓ
  have hΓ0 : 0 < Γ := div_pos hh hs
  set e := Real.exp (-h) with he
  have he0 : 0 < e := Real.exp_pos _
  have heE : e * Real.exp h = 1 := by rw [he, ← Real.exp_add]; simp
  have he1 : e < 1 := by rw [he]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hid : 4 * h * e = 2 * Γ * (1 - e ^ 2) := by
    have h1 : 2 * Real.sinh h * e = 1 - e ^ 2 := by
      rw [Real.sinh_eq, ← he]; linear_combination heE
    have h2 : Γ * Real.sinh h = h := by rw [hΓ]; field_simp
    linear_combination (2 * Γ) * h1 - (4 * e) * h2
  -- amount to charge first
  obtain ⟨p, hp⟩ : ∃ p : ℝ, e * (4 * p * h) = 2 * Γ := ⟨2 * Γ / (4 * h * e), by field_simp⟩
  set q := p * e with hq
  have hc : 0 < 2 * (1 - e ^ 2) := by nlinarith
  have cont : ∀ k, Continuous (Ut h p q k) := by
    intro k
    match k with
    | 0 => change Continuous fun s : ℝ => p / h + (0 + p / h * s); fun_prop
    | 1 => change Continuous fun _ : ℝ => (0 : ℝ); fun_prop
    | 2 => change Continuous fun s : ℝ => (1 - q) / h + (q + (1 - q) / h * s); fun_prop
    | k + 3 =>
      change Continuous fun s : ℝ => if k % 2 = 0 then 0 else 2 * (Real.exp (-h) * Real.exp s)
      by_cases hk : k % 2 = 0 <;> simp only [hk, ite_true, ite_false] <;> fun_prop
  have der : ∀ k s i, HasDerivAt (fun s => Xt h Γ p q k s i)
      ((twoSys.A (mt k)).mulVec (Xt h Γ p q k s) i + Ut h p q k s * twoSys.B (mt k) i) s := by
    intro k s i
    match k with
    | 0 =>
      fin_cases i
      · refine (d_lin 0 (p / h) s).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | 1 =>
      fin_cases i
      · refine (d_exp p s).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine (d_shear 0 (4 * p) s).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    | 2 =>
      fin_cases i
      · refine (d_lin q ((1 - q) / h) s).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · refine (d_exp (2 * Γ) s).congr_deriv ?_
        simp [twoSys, mt, Xt, Ut, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | k + 3 =>
      by_cases hk : k % 2 = 0
      · simp only [Xt, Ut, mt, hk, ite_true]
        fin_cases i
        · refine (d_exp 1 s).congr_deriv ?_
          simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · refine (d_shear (2 * Γ * Real.exp (-h)) 4 s).congr_deriv ?_
          simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp only [Xt, Ut, mt, hk, ite_false]
        fin_cases i
        · refine (d_grow (Real.exp (-h)) s).congr_deriv ?_
          simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · refine (d_exp (2 * Γ) s).congr_deriv ?_
          simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have join : ∀ k, Xt h Γ p q k h = Xt h Γ p q (k + 1) 0 := by
    intro k
    match k with
    | 0 => ext i; fin_cases i <;> simp [Xt]; field_simp
    | 1 => ext i; fin_cases i <;> simp [Xt, ← he, hq]; linarith
    | 2 => ext i; fin_cases i <;> simp [Xt, ← he]; field_simp; ring
    | k + 3 =>
      by_cases hk : k % 2 = 0
      · have hk' : ¬ (k + 1) % 2 = 0 := by omega
        rw [show k + 3 + 1 = (k + 1) + 3 by ring]
        simp only [Xt, hk, hk', ite_true, ite_false, ← he]
        ext i; fin_cases i
        · simp
        · simp; linear_combination hid
      · have hk' : (k + 1) % 2 = 0 := by omega
        rw [show k + 3 + 1 = (k + 1) + 3 by ring]
        simp only [Xt, hk, hk', ite_true, ite_false, ← he]
        ext i; fin_cases i
        · simp [heE]
        · simp
  have pos : ∀ f : ℝ → ℝ, 0 ≤ ∫ s in (0 : ℝ)..h, f s ^ 2 := fun f =>
    intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _
  -- energy of the input
  set c₀ := ∑ k ∈ Finset.range 3, ∫ s in (0 : ℝ)..h, Ut h p q k s ^ 2 with hc₀
  have eIn : ∀ M : ℕ, ∑ k ∈ Finset.range (2 + 2 * M + 1), ∫ s in (0 : ℝ)..h, Ut h p q k s ^ 2 =
      c₀ + M * (2 * (1 - e ^ 2)) := by
    intro M
    induction M with
    | zero => simp [hc₀]
    | succ M ih =>
      rw [show 2 + 2 * (M + 1) + 1 = (2 + 2 * M + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have a1 : ∫ s in (0 : ℝ)..h, Ut h p q (2 + 2 * M + 1) s ^ 2 = 0 := by
        rw [show 2 + 2 * M + 1 = 2 * M + 3 by ring]
        have : (2 * M) % 2 = 0 := by omega
        simp [Ut, this]
      have a2 : ∫ s in (0 : ℝ)..h, Ut h p q (2 + 2 * M + 1 + 1) s ^ 2 = 2 * (1 - e ^ 2) := by
        rw [show 2 + 2 * M + 1 + 1 = (2 * M + 1) + 3 by ring]
        have : ¬ (2 * M + 1) % 2 = 0 := by omega
        simp only [Ut, this, ite_false]
        rw [int_grow, ← he]
        have : e ^ 2 * Real.exp h ^ 2 = 1 := by rw [← mul_pow, heE, one_pow]
        linear_combination 2 * this
      rw [a1, a2]; push_cast; ring
  have eOut : ∀ M : ℕ, (M : ℝ) * (Γ ^ 2 * (2 * (1 - e ^ 2))) ≤ ∑ k ∈ Finset.range (2 + 2 * M + 1),
      ∫ s in (0 : ℝ)..h, (twoSys.C (mt k) ⬝ᵥ Xt h Γ p q k s) ^ 2 := by
    intro M
    induction M with
    | zero => simpa using Finset.sum_nonneg fun k (_ : k ∈ Finset.range 3) => pos _
    | succ M ih =>
      rw [show 2 + 2 * (M + 1) + 1 = (2 + 2 * M + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have a2 : ∫ s in (0 : ℝ)..h, (twoSys.C (mt (2 + 2 * M + 1 + 1)) ⬝ᵥ Xt h Γ p q (2 + 2 * M + 1 + 1) s) ^ 2
          = Γ ^ 2 * (2 * (1 - e ^ 2)) := by
        rw [show 2 + 2 * M + 1 + 1 = (2 * M + 1) + 3 by ring]
        have : ¬ (2 * M + 1) % 2 = 0 := by omega
        simp only [Xt, mt, this, ite_false]
        simp only [twoSys, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, zero_add]
        rw [int_decay, ← he]; ring
      rw [a2]; push_cast
      have := pos fun s => twoSys.C (mt (2 + 2 * M + 1)) ⬝ᵥ Xt h Γ p q (2 + 2 * M + 1) s
      linarith
  refine ratio (c₀ := c₀) (Finset.sum_nonneg fun k _ => pos _) hc hΓ0.le fun M => ?_
  have := lower twoSys hh le_rfl hγ 0 (by intro v; ext i; fin_cases i <;>
      simp [twoSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) (2 + 2 * M) mt
    (Xt h Γ p q) (Ut h p q) (fun k _ => cont k) (fun k _ => der k)
    (by ext i; fin_cases i <;> simp [Xt]) (fun k _ => join k)
  rw [eIn] at this
  exact (ENNReal.ofReal_le_ofReal (eOut M)).trans this

end Part6

/-! ## 7. The three-mode system: lower bounds -/

section Part7
/-- States at the segment ends: alternately a lower and an upper shear, damped by `e`. -/
def st (e w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => if k % 2 = 0 then (e * (st e w k).1, e * ((st e w k).2 + w * (st e w k).1))
      else (e * ((st e w k).1 + w * (st e w k).2), e * (st e w k).2)

theorem st_growth {e w R : ℝ} (he : 0 < e) (hR : 0 < R) (heR : e * R = 1) (hw : R ^ 2 - 1 < w * R)
    (hR1 : 1 < R) : ∃ c G : ℝ, 0 < c ∧ 1 < G ∧ ∀ j : ℕ, c * G ^ j * R ≤ (st e w (2 * j + 2)).1 ∧
      c * G ^ j ≤ (st e w (2 * j + 2)).2 := by
  have hw0 : 0 < w := by
    have : 0 < w * R := by nlinarith
    exact pos_of_mul_pos_left this hR.le
  set G := e ^ 2 * (1 + w * R) with hG
  have e2 : e ^ 2 * R ^ 2 = 1 := by rw [← mul_pow, heR, one_pow]
  have hG1 : 1 < G := by
    have : e ^ 2 * R ^ 2 < e ^ 2 * (1 + w * R) := by gcongr; linarith
    linarith
  -- one double step
  have step : ∀ a b l : ℝ, 0 ≤ l → l * R ≤ a → l ≤ b →
      l * G * R ≤ e * (e * a + w * (e * (b + w * a))) ∧ l * G ≤ e * (e * (b + w * a)) := by
    intro a b l hl ha hb
    have h1 : l * G ≤ e * (e * (b + w * a)) := by
      calc l * G = e ^ 2 * (l + w * (l * R)) := by rw [hG]; ring
        _ ≤ e ^ 2 * (b + w * a) := by gcongr
        _ = _ := by ring
    refine ⟨?_, h1⟩
    have h2 : G * (R - w) ≤ e ^ 2 * R := by
      have : R * (G * (R - w)) ≤ R * (e ^ 2 * R) := by
        have : R * (e ^ 2 * R) - R * (G * (R - w)) = e ^ 2 * ((w * R) * (w * R - (R ^ 2 - 1))) := by
          rw [hG]; ring
        have h3 : 0 ≤ e ^ 2 * ((w * R) * (w * R - (R ^ 2 - 1))) := by
          have : 0 < w * R - (R ^ 2 - 1) := by linarith
          positivity
        linarith
      exact le_of_mul_le_mul_left this hR
    calc l * G * R = l * (G * (R - w)) + w * (l * G) := by ring
      _ ≤ l * (e ^ 2 * R) + w * (e * (e * (b + w * a))) := by gcongr
      _ = e ^ 2 * (l * R) + w * (e * (e * (b + w * a))) := by ring
      _ ≤ e ^ 2 * a + w * (e * (e * (b + w * a))) := by gcongr
      _ = _ := by ring
  have two : ∀ j : ℕ, st e w (2 * j + 2) = (e * (e * (st e w (2 * j)).1 + w * (e * ((st e w (2 * j)).2 + w * (st e w (2 * j)).1))),
      e * (e * ((st e w (2 * j)).2 + w * (st e w (2 * j)).1))) := by
    intro j
    have h0 : (2 * j) % 2 = 0 := by omega
    have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring]
    simp only [st, h0, h1, ite_true, ite_false]
  refine ⟨min (e * (e * 1 + w * (e * (0 + w * 1))) / R) (e * (e * (0 + w * 1))), G, by positivity, hG1, fun j => ?_⟩
  induction j with
  | zero =>
    rw [two]
    simp only [mul_zero, st, pow_zero, mul_one]
    constructor
    · rw [← le_div_iff₀ hR]; simp
    · simp
  | succ j ih =>
    rw [two, show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ, ← mul_assoc]
    exact step _ _ _ (by positivity) ih.1 ih.2

noncomputable def Xj (h c : ℝ) (M : ℕ) : ℕ → ℝ → Fin 2 → ℝ
  | 0, s => ![0 + 1 / h * s, 0]
  | k + 1, s =>
    if k = 2 * M then ![(st (Real.exp (-h)) (c * h) k).1 * Real.exp (-s), (st (Real.exp (-h)) (c * h) k).2 * Real.exp (-s)]
    else if k % 2 = 0 then ![(st (Real.exp (-h)) (c * h) k).1 * Real.exp (-s),
      Real.exp (-s) * ((st (Real.exp (-h)) (c * h) k).2 + c * (st (Real.exp (-h)) (c * h) k).1 * s)]
    else ![Real.exp (-s) * ((st (Real.exp (-h)) (c * h) k).1 + c * (st (Real.exp (-h)) (c * h) k).2 * s),
      (st (Real.exp (-h)) (c * h) k).2 * Real.exp (-s)]

noncomputable def Uj (h : ℝ) : ℕ → ℝ → ℝ
  | 0, s => 1 / h + (0 + 1 / h * s)
  | _ + 1, _ => 0

def mj (M : ℕ) : ℕ → Fin 3
  | 0 => 0
  | k + 1 => if k = 2 * M then 0 else if k % 2 = 0 then 2 else 1

theorem jump_top {T h : ℝ} (hh : 0 < h) (hT : h < T) {γ : ℝ≥0∞} (hγ : IsGainBound (jumpSys T) h γ) :
    γ = ⊤ := by
  have hT0 : 0 < T := hh.trans hT
  set c := 2 * Real.sinh T / T with hc
  set e := Real.exp (-h) with he
  have he0 : 0 < e := Real.exp_pos _
  have heE : e * Real.exp h = 1 := by rw [he, ← Real.exp_add]; simp
  have he1 : e < 1 := by rw [he]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hwR : Real.exp h ^ 2 - 1 < c * h * Real.exp h := by
    rw [← two_sinh_mul_exp]
    have h1 := sinh_ratio hh hT
    have : 2 * Real.sinh h < c * h := by
      rw [hc, div_mul_eq_mul_div, lt_div_iff₀ hT0]; linarith
    gcongr
  obtain ⟨c₁, G, hc1, hG, grow⟩ := st_growth he0 (Real.exp_pos h) heE hwR (Real.one_lt_exp_iff.2 hh)
  have pos : ∀ f : ℝ → ℝ, 0 ≤ ∫ s in (0 : ℝ)..h, f s ^ 2 := fun f =>
    intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _
  set c₀ := ∫ s in (0 : ℝ)..h, Uj h 0 s ^ 2 with hc0
  -- the bound supplied by the signal with `2M` shears
  have main : ∀ M : ℕ, ENNReal.ofReal ((st e (c * h) (2 * M)).1 ^ 2 * (1 - e ^ 2) / 2) ≤
      γ ^ 2 * ENNReal.ofReal c₀ := by
    intro M
    have at0 : ∀ k, Xj h c M (k + 1) 0 = ![(st e (c * h) k).1, (st e (c * h) k).2] := by
      intro k
      simp only [Xj, ← he]
      split_ifs <;> simp
    have := lower (jumpSys T) hh le_rfl hγ 0 (by intro v; ext i; fin_cases i <;>
        simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) (2 * M + 1) (mj M)
      (Xj h c M) (Uj h) ?_ ?_ ?_ ?_
    · have e1 : ∑ k ∈ Finset.range (2 * M + 1 + 1), ∫ s in (0 : ℝ)..h, Uj h k s ^ 2 = c₀ := by
        rw [Finset.sum_range_succ', ← hc0]; simp [Uj]
      rw [e1] at this
      refine (ENNReal.ofReal_le_ofReal ?_).trans this
      have e2 : ∫ s in (0 : ℝ)..h, ((jumpSys T).C (mj M (2 * M + 1)) ⬝ᵥ Xj h c M (2 * M + 1) s) ^ 2 =
          (st e (c * h) (2 * M)).1 ^ 2 * (1 - e ^ 2) / 2 := by
        simp only [Xj, mj, ite_true]
        simp only [jumpSys, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, add_zero]
        rw [int_decay]
      rw [← e2]
      exact Finset.single_le_sum (f := fun k => ∫ s in (0 : ℝ)..h, ((jumpSys T).C (mj M k) ⬝ᵥ Xj h c M k s) ^ 2)
        (fun k _ => pos _) (Finset.mem_range.2 (Nat.lt_succ_self _))
    · intro k _
      match k with
      | 0 => change Continuous fun s : ℝ => 1 / h + (0 + 1 / h * s); fun_prop
      | k + 1 => change Continuous fun _ : ℝ => (0 : ℝ); fun_prop
    · intro k _ s i
      match k with
      | 0 =>
        fin_cases i
        · refine (d_lin 0 (1 / h) s).congr_deriv ?_
          simp [jumpSys, mj, Xj, Uj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
          simp [jumpSys, mj, Xj, Uj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | k + 1 =>
        by_cases h1 : k = 2 * M
        · simp only [Xj, Uj, mj, h1, ite_true]
          fin_cases i
          · refine (d_exp _ s).congr_deriv ?_
            simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · refine (d_exp _ s).congr_deriv ?_
            simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · by_cases h2 : k % 2 = 0
          · simp only [Xj, Uj, mj, h1, h2, ite_true, ite_false]
            fin_cases i
            · refine (d_exp _ s).congr_deriv ?_
              simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            · refine (d_shear _ _ s).congr_deriv ?_
              simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hc]; ring
          · simp only [Xj, Uj, mj, h1, h2, ite_false]
            fin_cases i
            · refine (d_shear _ _ s).congr_deriv ?_
              simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hc]; ring
            · refine (d_exp _ s).congr_deriv ?_
              simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [Xj]
    · intro k hk
      rw [at0]
      match k with
      | 0 => ext i; fin_cases i <;> simp [Xj, st]; field_simp
      | k + 1 =>
        have h1 : ¬ k = 2 * M := by omega
        by_cases h2 : k % 2 = 0
        · simp only [Xj, st, h1, h2, ite_true, ite_false, ← he]
          ext i; fin_cases i <;> simp <;> first | ring1 | (left; ring1)
        · simp only [Xj, st, h1, h2, ite_false, ← he]
          ext i; fin_cases i <;> simp <;> first | ring1 | (left; ring1)
  by_contra hne
  have hfin : γ ^ 2 * ENNReal.ofReal c₀ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hne) ENNReal.ofReal_ne_top
  set B := (γ ^ 2 * ENNReal.ofReal c₀).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hd : 0 < (1 - e ^ 2) / 2 := by nlinarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((B / ((1 - e ^ 2) / 2) + 1) / c₁) hG
  have h1 := main (j + 1)
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff hB0,
    show 2 * (j + 1) = 2 * j + 2 by ring] at h1
  have h2 := (grow j).1
  have h3 : B / ((1 - e ^ 2) / 2) + 1 < c₁ * G ^ j := by
    rw [div_lt_iff₀ hc1] at hj; linarith
  have h4 : c₁ * G ^ j ≤ c₁ * G ^ j * Real.exp h :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp hh.le)
  have h5 : 0 ≤ B / ((1 - e ^ 2) / 2) := by positivity
  set a := (st e (c * h) (2 * j + 2)).1
  have h6 : B / ((1 - e ^ 2) / 2) < a ^ 2 := by nlinarith
  rw [div_lt_iff₀ hd] at h6
  linarith

/-- The constant signal already has gain one. -/
theorem jump_one {T h : ℝ} (hh : 0 < h) {γ : ℝ≥0∞} (hγ : IsGainBound (jumpSys T) h γ) : 1 ≤ γ := by
  let X : ℕ → ℝ → Fin 2 → ℝ := fun k s => if k = 0 then ![0 + 1 / h * s, 0] else ![1, 0]
  let U : ℕ → ℝ → ℝ := fun k s => if k = 0 then 1 / h + (0 + 1 / h * s) else 1
  have pos : ∀ f : ℝ → ℝ, 0 ≤ ∫ s in (0 : ℝ)..h, f s ^ 2 := fun f =>
    intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _
  have := ratio (γ := γ) (c₀ := ∫ s in (0 : ℝ)..h, U 0 s ^ 2) (c := h) (K := 1) (pos _) hh zero_le_one fun M => ?_
  · simpa using this
  have := lower (jumpSys T) hh le_rfl hγ 0 (by intro v; ext i; fin_cases i <;>
      simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) M (fun _ => 0) X U ?_ ?_ ?_ ?_
  · have e1 : ∑ k ∈ Finset.range (M + 1), ∫ s in (0 : ℝ)..h, U k s ^ 2 =
        (∫ s in (0 : ℝ)..h, U 0 s ^ 2) + M * h := by
      rw [Finset.sum_range_succ']; simp [U]; ring
    rw [e1] at this
    refine (ENNReal.ofReal_le_ofReal ?_).trans this
    rw [Finset.sum_range_succ']
    have := pos fun s => (jumpSys T).C 0 ⬝ᵥ X 0 s
    simp [X, jumpSys, dotProduct, Fin.sum_univ_two] at this ⊢
    linarith
  · intro k _
    by_cases hk : k = 0
    · simp only [U, hk, ite_true]; fun_prop
    · simp only [U, hk, ite_false]; fun_prop
  · intro k _ s i
    by_cases hk : k = 0
    · simp only [X, U, hk, ite_true]
      fin_cases i
      · refine (d_lin 0 (1 / h) s).congr_deriv ?_
        simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
        simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [X, U, hk, ite_false]
      fin_cases i
      · refine (hasDerivAt_const s (1 : ℝ)).congr_deriv ?_
        simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
        simp [jumpSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [X]
  · intro k _
    by_cases hk : k = 0
    · subst hk; ext i; fin_cases i <;> simp [X]; field_simp
    · simp [X, hk]

end Part7

/-! ## 8. The gain functions -/

section Part8
open Filter Topology
variable {ι : Type} {n : ℕ}

theorem DwellSignal.anti {τ τ' : ℝ} (h : τ ≤ τ') {σ : ℝ → ι} (hσ : DwellSignal τ' σ) : DwellSignal τ σ := by
  obtain ⟨S, h1, h2, h3⟩ := hσ
  exact ⟨S, h1, fun a ha b hb hab => h.trans (h2 a ha b hb hab), h3⟩

theorem IsGainBound.mono_dwell {P : SwitchedSystem ι n} {τ τ' : ℝ} (h : τ ≤ τ') {γ : ℝ≥0∞}
    (hγ : IsGainBound P τ γ) : IsGainBound P τ' γ :=
  fun σ u x hσ hu hx => hγ σ u x (hσ.anti h) hu hx

/-- The gain never increases with the dwell time. -/
theorem gain_antitone (P : SwitchedSystem ι n) : Antitone (gain P) :=
  fun _ _ h => sInf_le_sInf fun _ hγ => IsGainBound.mono_dwell h hγ

theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht
    (fun x _ => (hasDerivAt_sinh' x).continuousAt.continuousWithinAt) fun x _ => hasDerivAt_sinh' x
  have : 1 ≤ Real.cosh c := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp c, Real.add_one_le_exp (-c)]
  rw [hc, le_div_iff₀ (by linarith)] at this
  simpa using this

/-- **Closed form.** The gain of the two-mode system at dwell time `τ > 0` is `τ / sinh τ`. -/
theorem gain_twoSys {τ : ℝ} (hτ : 0 < τ) : gain twoSys τ = ENNReal.ofReal (τ / Real.sinh τ) := by
  have hs := sinh_pos' hτ
  refine le_antisymm (sInf_le (two_bound hτ.le (div_pos hτ hs) fun t ht => ?_))
    (le_sInf fun γ hγ => two_lower hτ hγ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact sinh_ratio_le hτ ht

theorem gain_twoSys_zero : gain twoSys 0 = 1 := by
  refine le_antisymm (sInf_le ?_) (le_sInf fun γ hγ => ?_)
  · have := two_bound (τ := 0) (Γ := 1) le_rfl one_pos fun t ht => by rw [one_mul]; exact self_le_sinh ht
    simpa using this
  · have lim : Tendsto (fun h : ℝ => ENNReal.ofReal (h / Real.sinh h)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 1)) := by
      refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sinh' 0)).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
      have h2 := h1.inv₀ (by simp)
      simp only [Real.cosh_zero, inv_one] at h2
      refine h2.congr fun h => ?_
      simp [slope_def_field]
    rw [ENNReal.ofReal_one] at lim
    exact le_of_tendsto lim (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) =>
      two_lower hh (hγ.mono_dwell hh.le))

/-- **Jump.** The gain is infinite for dwell times below `T` and equal to one from `T` on. -/
theorem gain_jumpSys {T τ : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) :
    gain (jumpSys T) τ = if τ < T then ⊤ else 1 := by
  split_ifs with h
  · refine top_le_iff.1 (le_sInf fun γ hγ => ?_)
    have h1 : τ ≤ max τ (T / 2) := le_max_left _ _
    have h2 : 0 < max τ (T / 2) := lt_max_of_lt_right (by linarith)
    exact (jump_top h2 (max_lt h (by linarith)) (hγ.mono_dwell h1)).ge
  · push Not at h
    exact le_antisymm (sInf_le (jump_bound hT h)) (le_sInf fun γ hγ => jump_one (hT.trans_le h) hγ)

/-- The gain is not a continuous function of the dwell time. -/
theorem gain_not_continuous {T : ℝ} (hT : 0 < T) :
    ¬ ContinuousWithinAt (gain (jumpSys T)) (Ici 0) T := by
  intro hc
  have h1 : Tendsto (gain (jumpSys T)) (𝓝[Ioo 0 T] T) (𝓝 1) := by
    have := hc.mono (show Ioo 0 T ⊆ Ici 0 from fun x hx => hx.1.le)
    rw [ContinuousWithinAt, gain_jumpSys hT hT.le, ite_eq_right (lt_irrefl _)] at this
    exact this
  have h2 : Tendsto (gain (jumpSys T)) (𝓝[Ioo 0 T] T) (𝓝 ⊤) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
      rw [gain_jumpSys hT ht.1.le, ite_eq_left ht.2])
  have : (𝓝[Ioo 0 T] T).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
  exact absurd (tendsto_nhds_unique h1 h2) (by simp)

theorem gain_twoSys_ne_top {τ : ℝ} (hτ : 0 ≤ τ) : gain twoSys τ ≠ ⊤ := by
  rcases hτ.eq_or_lt with rfl | h
  · simp [gain_twoSys_zero]
  · simp [gain_twoSys h]

theorem exp_one_bounds : (2.64 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.77 := by
  constructor
  · have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; nlinarith
  · have h := Real.add_one_le_exp (-(1 / 32) : ℝ)
    have h1 : Real.exp (-1) = Real.exp (-(1 / 32)) ^ 32 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (31 / 32 : ℝ) ^ 32 ≤ Real.exp (-1) := by
      rw [h1]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 32
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos 1
    have h5 : (31 / 32 : ℝ) ^ 32 * Real.exp 1 ≤ 1 := by
      calc _ ≤ Real.exp (-1) * Real.exp 1 := by gcongr
        _ = 1 := h3
    have h6 : (1 / 2.77 : ℝ) < (31 / 32 : ℝ) ^ 32 := by norm_num
    nlinarith

/-- The gain is not a convex function of the dwell time: compare the values at `0`, `1`, `2`. -/
theorem gain_not_convex : ¬ ConvexOn ℝ (Ici 0) fun τ => (gain twoSys τ).toReal := by
  intro hc
  have h := hc.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (2 : ℝ) ∈ Ici 0 by simp)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hs := sinh_pos' one_pos
  have hcp := Real.cosh_pos 1
  have e2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
    rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul]; norm_num
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, gain_twoSys one_pos, gain_twoSys two_pos, gain_twoSys_zero, e2,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h
  have h1 : 2 * Real.cosh 1 ≤ Real.sinh 1 * Real.cosh 1 + 1 := by
    have : (1 / Real.sinh 1) * (2 * Real.sinh 1 * Real.cosh 1) ≤
        (1 / 2 * 1 + 1 / 2 * (2 / (2 * Real.sinh 1 * Real.cosh 1))) * (2 * Real.sinh 1 * Real.cosh 1) := by
      gcongr
    field_simp at this
    nlinarith
  obtain ⟨b1, b2⟩ := exp_one_bounds
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have l1 : (1 / 2.77 : ℝ) < Real.exp (-1) := by
    rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.exp_pos (-1)]
  have hs1 : Real.sinh 1 < 1.21 := by rw [Real.sinh_eq]; norm_num at l1 ⊢; linarith
  have hc1 : 1.5 < Real.cosh 1 := by rw [Real.cosh_eq]; norm_num at l1 ⊢; linarith
  nlinarith

/-- Every eigenvalue has negative real part. -/
def Hurwitz (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → (A.map Complex.ofReal).mulVec v = μ • v → μ.re < 0

theorem hurwitz_of_tri {a b : ℝ} (h : a = 0 ∨ b = 0) : Hurwitz !![-1, a; b, -1] := by
  intro μ v hv he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have : μ = -1 := by
    by_contra hne
    have hne' : μ + 1 ≠ 0 := fun h => hne (by linear_combination h)
    apply hv
    rcases h with rfl | rfl
    · have v0 : v 0 = 0 := by
        have : (μ + 1) * v 0 = 0 := by simp at h0; linear_combination -h0
        exact (mul_eq_zero.1 this).resolve_left hne'
      have v1 : v 1 = 0 := by
        have : (μ + 1) * v 1 = 0 := by rw [v0] at h1; linear_combination -h1
        exact (mul_eq_zero.1 this).resolve_left hne'
      ext i; fin_cases i <;> simp [v0, v1]
    · have v1 : v 1 = 0 := by
        have : (μ + 1) * v 1 = 0 := by simp at h1; linear_combination -h1
        exact (mul_eq_zero.1 this).resolve_left hne'
      have v0 : v 0 = 0 := by
        have : (μ + 1) * v 0 = 0 := by rw [v1] at h0; linear_combination -h0
        exact (mul_eq_zero.1 this).resolve_left hne'
      ext i; fin_cases i <;> simp [v0, v1]
  simp [this]

theorem twoSys_hurwitz (p : Fin 2) : Hurwitz (twoSys.A p) := by
  fin_cases p
  · exact hurwitz_of_tri (Or.inl rfl)
  · exact hurwitz_of_tri (Or.inl rfl)

theorem jumpSys_hurwitz (T : ℝ) (p : Fin 3) : Hurwitz ((jumpSys T).A p) := by
  fin_cases p
  · exact hurwitz_of_tri (Or.inl rfl)
  · exact hurwitz_of_tri (Or.inr rfl)
  · exact hurwitz_of_tri (Or.inl rfl)

end Part8

end OAMD.DwellGain
