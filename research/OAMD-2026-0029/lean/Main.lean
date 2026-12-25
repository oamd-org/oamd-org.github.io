import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! Mocanu's operator on the whole real line. The toolkit in this first
section is reused from our study OAMD-2026-0002 (sharp second Hankel bound). -/
open scoped ComplexConjugate Topology
open Filter Metric
namespace OAMD.Mocanu
noncomputable section

def D (f : ℂ → ℂ) := dslope f 0
def U : Set ℂ := ball (0 : ℂ) 1
def disk (f : ℂ → ℂ) := DifferentiableOn ℂ f U ∧ ∀ z ∈ U, ‖f z‖ ≤ 1

theorem origin : (0:ℂ) ∈ U := mem_ball_self one_pos
theorem near : U ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos

theorem peel (f : ℂ → ℂ) (z : ℂ) : z * D f z = f z - f 0 := by
  simpa only [D,sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

theorem holo {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (D f) U :=
  (Complex.differentiableOn_dslope near).mpr hf

theorem schwarz {f : ℂ → ℂ} (hf : disk f) (h : f 0 = 0) : disk (D f) := by
  refine ⟨holo hf.1, fun z hz => ?_⟩
  have hm : Set.MapsTo f U (closedBall (f 0) 1) := by
    rw [h]
    exact fun w hw => mem_closedBall_zero_iff.mpr (hf.2 w hw)
  simpa [D] using Complex.norm_dslope_le_div_of_mapsTo_ball hf.1 hm hz
theorem diskIdentity (a z : ℂ) :
    ‖1 - conj a * z‖^2 - ‖z - a‖^2 = (1 - ‖a‖^2)*(1 - ‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring
theorem extend {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (h : ∀ z ∈ U, z*f z = z*g z) :
    Set.EqOn f g U := by
  have e : f =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with z hz hn
    exact mul_left_cancel₀ (show z ≠ 0 from hn) (h z hz)
  intro z hz
  by_cases h0 : z = 0
  · subst z
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf.differentiableAt near).continuousAt.continuousWithinAt)
      ((hg.differentiableAt near).continuousAt.continuousWithinAt) e
  exact mul_left_cancel₀ h0 (h z hz)

theorem step {g : ℂ → ℂ} (hg : disk g) :
    ∃ h, disk h ∧ ∀ z ∈ U, D g z = h z * (1 - conj (g 0)*g z) := by
  rcases (hg.2 0 origin).eq_or_lt with eq|lt
  · have hm : IsMaxOn (norm ∘ g) U 0 := fun z hz => (hg.2 z hz).trans_eq eq.symm
    have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0:ℂ) (1:ℝ)).isPreconnected isOpen_ball hg.1 origin hm
    refine ⟨fun _ => 0, ⟨differentiableOn_const _,by simp⟩, ?_⟩
    apply extend (holo hg.1) (by simp only [zero_mul]; exact differentiableOn_const _)
    intro z hz
    rw [peel,show g z = g 0 from e hz]
    ring
  let d : ℂ → ℂ := fun z => 1 - conj (g 0) * g z
  have hd : DifferentiableOn ℂ d U := by
    exact (differentiableOn_const _).sub ((differentiableOn_const _).mul hg.1)
  have hn : ∀ z ∈ U, d z ≠ 0 := by
    intro z hz
    apply sub_ne_zero.mpr
    intro he
    have hh := congrArg norm he
    rw [norm_one,norm_mul,RCLike.norm_conj] at hh
    exact (lt_irrefl (1:ℝ)) (hh.trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) (hg.2 z hz)).trans_lt lt))
  let F := fun z => (g z - g 0)/d z
  have hf : disk F := by
    refine ⟨(hg.1.sub_const _).div hd hn, fun z hz => ?_⟩
    have h1 := hg.2 z hz
    have h := diskIdentity (g 0) (g z)
    have pos : 0 ≤ (1 - ‖g 0‖^2)*(1 - ‖g z‖^2) :=
      mul_nonneg (by nlinarith [norm_nonneg (g 0)]) (by nlinarith [norm_nonneg (g z)])
    have bound : ‖g z - g 0‖ ≤ ‖d z‖ := by
      unfold d
      nlinarith [norm_nonneg (g z - g 0), norm_nonneg (1 - conj (g 0)*g z)]
    exact (norm_div _ _).trans_le ((div_le_one (norm_pos_iff.mpr (hn z hz))).mpr bound)
  have zero : F 0 = 0 := by simp [F]
  have hs := schwarz hf zero
  refine ⟨D F,hs,extend (holo hg.1) (hs.1.mul hd) ?_⟩
  intro z hz
  rw [peel,← mul_assoc,peel,zero,sub_zero]
  exact (div_mul_cancel₀ _ (hn z hz)).symm

def E (n : ℂ) (f : ℂ → ℂ) (z : ℂ) := n * f z + z * deriv f z

theorem eH {f : ℂ → ℂ} (n : ℂ) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (E n f) U :=
  ((differentiableOn_const _).mul hf).add (differentiableOn_id.mul (hf.deriv isOpen_ball))

theorem e0 (n : ℂ) (f : ℂ → ℂ) : E n f 0 = n*f 0 := by simp [E]

theorem dEuler {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    Set.EqOn (deriv f) (E 1 (D f)) U := by
  intro z hz
  have h : f = fun x => x * D f x + f 0 := by
    funext x
    rw [peel, sub_add_cancel]
  have hd := (holo hf).differentiableAt (isOpen_ball.mem_nhds hz)
  have dif := (((hasDerivAt_id' z).mul hd.hasDerivAt).add_const (f 0)).deriv
  rw [show deriv f z = deriv (fun x => x * D f x + f 0) z from congrArg (fun k => deriv k z) h]
  exact dif

theorem eShift {f : ℂ → ℂ} (n : ℂ) (hf : DifferentiableOn ℂ f U) :
    Set.EqOn (D (E n f)) (E (n+1) (D f)) U := by
  apply extend (holo (eH n hf)) (eH _ (holo hf))
  intro z hz
  rw [peel,e0]
  unfold E
  rw [dEuler hf hz]
  unfold E
  linear_combination -n * (peel f z)

theorem dEq {f g : ℂ → ℂ} (e : Set.EqOn f g U) :
    Set.EqOn (D f) (D g) U := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    simp only [D,dslope_same]
    exact (show f =ᶠ[𝓝 (0:ℂ)] g from e.eventuallyEq_of_mem near).deriv_eq
  apply mul_left_cancel₀ hz0
  rw [peel,peel,e hz,e origin]

theorem e1 {f : ℂ → ℂ} (n : ℂ) (hf : DifferentiableOn ℂ f U) :
    D (E n f) 0 = (n+1)*D f 0 := (eShift n hf origin).trans (e0 _ _)

theorem e2 {f : ℂ → ℂ} (n : ℂ) (hf : DifferentiableOn ℂ f U) :
    D (D (E n f)) 0 = (n+1+1)*D (D f) 0 :=
  (dEq (eShift n hf) origin).trans (e1 _ (holo hf))

theorem prod {v h : ℂ → ℂ} (hv : DifferentiableOn ℂ v U) (hh : DifferentiableOn ℂ h U) :
    Set.EqOn (D (fun z => v z*h z)) (fun z => D v z*h z + v 0*D h z) U := by
  apply extend (holo (hv.mul hh)) (((holo hv).mul hh).add ((differentiableOn_const _).mul (holo hh)))
  intro z hz
  rw [peel]
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [mul_add,← mul_assoc,peel,mul_left_comm z (v 0),peel]
  ring

theorem prod2 {v h : ℂ → ℂ} (hv : DifferentiableOn ℂ v U) (hh : DifferentiableOn ℂ h U) :
    D (D (fun z => v z*h z)) 0 = D (D v) 0*h 0 + D v 0*D h 0 + v 0*D (D h) 0 := by
  rw [dEq (prod hv hh) origin]
  have dv := (holo hv).differentiableAt near
  have dh := hh.differentiableAt near
  have dd := (holo hh).differentiableAt near
  have eq := ((dv.hasDerivAt.mul dh.hasDerivAt).add (dd.hasDerivAt.const_mul (v 0))).deriv
  simp only [D,dslope_same] at eq ⊢
  exact eq

theorem cayley (p : ℂ) (hp : 0 < p.re) :
    p + 1 ≠ 0 ∧ ‖(p-1)/(p+1)‖ ≤ 1 := by
  have hn : p + 1 ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    simp at h
    linarith
  refine ⟨hn, ?_⟩
  rw [norm_div,div_le_one (norm_pos_iff.mpr hn)]
  have eq : ‖p+1‖^2 - ‖p-1‖^2 = 4*p.re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  nlinarith [norm_nonneg (p+1),norm_nonneg (p-1)]


theorem first {p : ℂ → ℝ} (hp : ContinuousOn p U) (one : 0 < p 0)
    (w : ℂ) (hw : w ∈ U) (bad : p w ≤ 0) :
    ∃ z ∈ U, z ≠ 0 ∧ p z = 0 ∧ ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → 0 ≤ p v := by
  let s := closedBall (0:ℂ) ‖w‖
  have sub : s ⊆ U := closedBall_subset_ball (mem_ball_zero_iff.mp hw)
  have hc := (hp.mono sub).preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Iic (a := (0:ℝ)))
  have hk := (isCompact_closedBall (0:ℂ) ‖w‖).of_isClosed_subset hc Set.inter_subset_left
  obtain ⟨z,hz,minz⟩ := hk.exists_isMinOn
    ⟨w,mem_closedBall_zero_iff.mpr le_rfl,bad⟩ continuous_norm.continuousOn
  have zu := sub hz.1
  have neg : p z ≤ 0 := hz.2
  have nz : z ≠ 0 := by rintro rfl; exact one.not_ge neg
  have inn : ∀ v ∈ ball (0:ℂ) ‖z‖, (0:ℝ) ≤ p v := by
    intro v hv
    by_contra! hh
    have lt := mem_ball_zero_iff.mp hv
    exact lt.not_ge (minz (a := v) ⟨mem_closedBall_zero_iff.mpr
      (lt.le.trans (mem_closedBall_zero_iff.mp hz.1)),hh.le⟩)
  have outer : ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → 0 ≤ p v := by
    intro v hv
    have hvu := sub (mem_closedBall_zero_iff.mpr (hv.trans (mem_closedBall_zero_iff.mp hz.1)))
    have hcl : v ∈ closure (ball (0:ℂ) ‖z‖) := by
      rw [closure_ball _ (norm_ne_zero_iff.mpr nz)]
      exact mem_closedBall_zero_iff.mpr hv
    exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
      ((hp.continuousAt (isOpen_ball.mem_nhds hvu)).continuousWithinAt) inn
  exact ⟨z,zu,nz,le_antisymm neg (outer z le_rfl),outer⟩

theorem contact (P : ℂ → ℂ) (z : ℂ) (hd : DifferentiableAt ℂ P z)
    (hz : (P z).re = 0) (hm : ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → 0 ≤ (P v).re) :
    (z * deriv P z).im = 0 := by
  let g := fun t : ℂ => z * Complex.exp (t*Complex.I)
  have hdg : HasDerivAt g (z*Complex.I) (0:ℂ) := by
    simpa only [g, zero_mul, Complex.exp_zero, one_mul] using
      ((((hasDerivAt_id' (0:ℂ)).mul_const Complex.I).cexp).const_mul z)
  have hP : HasDerivAt P (deriv P z) (g 0) := by simpa [g] using hd.hasDerivAt
  have h := (hP.comp (0:ℂ) hdg)
  have ht : HasDerivAt (P ∘ g) (deriv P z * (z*Complex.I)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact h
  have e : IsLocalMin (fun t : ℝ => ((P ∘ g) t).re) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [Function.comp_apply,g,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,hz]
    exact hm _ (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one])
  have id := e.hasDerivAt_eq_zero ht.real_of_complex
  rw [show deriv P z * (z * Complex.I) = (z*deriv P z)*Complex.I by ring,
      Complex.mul_I_re,neg_eq_zero] at id
  exact id
def J (a : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  (1-(a:ℂ))*(z*deriv f z/f z) + (a:ℂ)*(1+z*deriv (deriv f) z/deriv f z)


theorem rewriteJ {a : ℝ} {f P : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hp : DifferentiableOn ℂ P U) (e : ∀ z ∈ U, z*deriv f z = f z*P z)
    {z : ℂ} (hu : z ∈ U) (hn : z ≠ 0) (h1 : deriv f z ≠ 0) (h2 : f z ≠ 0) :
    J a f z = P z + (a:ℂ) * (z * deriv P z / P z) := by
  have he : (fun t => t * deriv f t) =ᶠ[𝓝 z] (fun t => f t * P t) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with t ht using e t ht
  have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hu
  have l := ((hasDerivAt_id' z).mul ((hf.deriv isOpen_ball).differentiableAt n).hasDerivAt).deriv
  have r := ((hf.differentiableAt n).hasDerivAt.mul (hp.differentiableAt n).hasDerivAt).deriv
  have q : 1*deriv f z + z*deriv (deriv f) z = deriv f z*P z + f z*deriv P z :=
    l.symm.trans (he.deriv_eq.trans r)
  have nz : P z ≠ 0 := by
    intro h
    exact mul_ne_zero hn h1 ((e z hu).trans (by rw [h,mul_zero]))
  have q1 : 1+z*deriv (deriv f) z/deriv f z =
      P z + z * deriv P z / P z := by
    field_simp
    linear_combination P z * q - deriv P z * (e z hu)
  unfold J
  rw [q1,e z hu,mul_div_cancel_left₀ _ h2]
  ring


def L (z : ℂ) := (1+z)/(1-z)

theorem den {z : ℂ} (hz : z ∈ U) : 1-z ≠ 0 ∧ 1+z ≠ 0 := by
  have h := mem_ball_zero_iff.mp hz
  constructor
  · intro e
    rw [← sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  intro e
  have he : z = -1 := by linear_combination e
  rw [he,norm_neg,norm_one] at h
  exact lt_irrefl _ h

theorem lDer {z : ℂ} (hz : z ∈ U) : HasDerivAt L (2/(1-z)^2) z := by
  have hn := (den hz).1
  have h := ((hasDerivAt_id' z).const_add 1).div ((hasDerivAt_id' z).const_sub 1) hn
  apply h.congr_deriv
  ring

theorem lH : DifferentiableOn ℂ L U :=
  fun _ hz => (lDer hz).differentiableAt.differentiableWithinAt

theorem lPos (z : ℂ) (hz : z ∈ U) : 0 < (L z).re := by
  have h := mem_ball_zero_iff.mp hz
  have h1 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hn := Complex.normSq_pos.mpr (den hz).1
  rw [L,Complex.div_re,← add_div]
  apply div_pos _ hn
  simp only [Complex.normSq_apply] at h1
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.sub_re,Complex.sub_im]
  nlinarith


theorem taylor {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : p.coeff n = D^[n] f 0 := by
  have e := (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at e
  exact e


theorem linear (f g : ℂ → ℂ) (a : ℂ) (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) :
    Set.EqOn (D (fun z => f z+a*g z)) (fun z => D f z+a*D g z) U := by
  apply extend (holo (hf.add ((differentiableOn_const _).mul hg)))
    ((holo hf).add ((differentiableOn_const _).mul (holo hg)))
  intro z _
  rw [peel]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [mul_add, mul_left_comm z a, peel, peel]
  ring


theorem series {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ a : ℕ → ℂ, ∀ z ∈ U, HasSum (fun n => a n*z^n) (f z) := by
  refine ⟨fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0, ?_⟩
  intro z hz
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  simpa only [sub_zero,smul_eq_mul,mul_right_comm,mul_assoc,mul_comm,mul_left_comm] using h


theorem primitive {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (f0 : F 0 = 1) (b : ℝ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧ B 0 = 0 ∧
      ∀ z ∈ U, z*deriv B z = (b:ℂ)*(F z-1) := by
  have h : DifferentiableOn ℂ (fun z => (b:ℂ)*D F z) (ball 0 1) :=
    (differentiableOn_const _).mul (holo hf)
  obtain ⟨B,b0,d⟩ := h.isExactOn_ball.with_val_at 0 0
  refine ⟨B,fun z hz => (d z hz).differentiableAt.differentiableWithinAt,b0,?_⟩
  intro z hz
  rw [(d z hz).deriv,mul_left_comm,peel,f0]

/-- Normalised functions with `f f'` zero-free off the origin and `Re J a f > d`. -/
def Class (a d : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
  (∀ z ∈ U, deriv f z ≠ 0) ∧ (∀ z ∈ U, z ≠ 0 → f z ≠ 0 ∧ d < (J a f z).re)

theorem data {a d : ℝ} (hd : d < 1) {f : ℂ → ℂ} (hc : Class a d f) :
    ∃ P F : ℂ → ℂ, DifferentiableOn ℂ P U ∧ DifferentiableOn ℂ F U ∧ P 0 = 1 ∧ F 0 = 1 ∧
      (∀ z ∈ U, P z ≠ 0) ∧ (∀ z ∈ U, z*deriv f z = f z*P z) ∧
      (∀ z ∈ U, F z = P z + (a:ℂ)*(E 0 P z/P z)) ∧ (∀ z ∈ U, d < (F z).re) ∧
      ∀ z ∈ U, z ≠ 0 → F z = J a f z := by
  obtain ⟨hf,f0,f1,dn,valid⟩ := hc
  let P := fun z => deriv f z / D f z
  have d0 : D f 0 = 1 := by rw [D,dslope_same,f1]
  have nd : ∀ z ∈ U, D f z ≠ 0 := by
    intro z hz
    by_cases h : z = 0
    · rw [h,d0]; exact one_ne_zero
    intro e
    have q := peel f z
    rw [e,mul_zero,f0,sub_zero] at q
    exact (valid z hz h).1 q.symm
  have hp : DifferentiableOn ℂ P U := (hf.deriv isOpen_ball).div (holo hf) nd
  have p0 : P 0 = 1 := by simp [P,d0,f1]
  have pn : ∀ z ∈ U, P z ≠ 0 := fun z hz => div_ne_zero (dn z hz) (nd z hz)
  have e : ∀ z ∈ U, z*deriv f z = f z*P z := by
    intro z hz
    have e1 := peel f z
    rw [f0,sub_zero] at e1
    unfold P
    rw [← e1,mul_assoc,mul_div_cancel₀ _ (nd z hz)]
  let F := fun z => P z+(a:ℂ)*(E 0 P z/P z)
  have hF : DifferentiableOn ℂ F U :=
    hp.add ((differentiableOn_const _).mul ((eH 0 hp).div hp pn))
  have F0 : F 0 = 1 := by simp [F,e0,p0]
  have eqJ : ∀ z ∈ U, z ≠ 0 → F z = J a f z := by
    intro z hz nz
    rw [rewriteJ hf hp e hz nz (dn z hz) (valid z hz nz).1]
    simp [F,E]
  refine ⟨P,F,hp,hF,p0,F0,pn,e,fun _ _ => rfl,?_,eqJ⟩
  intro z hz
  by_cases nz : z = 0
  · rw [nz,F0]; simpa using hd
  rw [eqJ z hz nz]
  exact (valid z hz nz).2

/-- The first two coefficient equations. -/
theorem coeffs {a : ℝ} {f P F : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (f0 : f 0 = 0)
    (f1 : deriv f 0 = 1) (hp : DifferentiableOn ℂ P U) (hF : DifferentiableOn ℂ F U)
    (p0 : P 0 = 1) (F0 : F 0 = 1) (pn : ∀ z ∈ U, P z ≠ 0)
    (eq : ∀ z ∈ U, z*deriv f z = f z*P z)
    (eF : ∀ z ∈ U, F z = P z + (a:ℂ)*(E 0 P z/P z)) :
    (1+(a:ℂ))*D (D f) 0 = D F 0 ∧
    (1+2*(a:ℂ))*(2*D (D (D f)) 0-D (D f) 0^2) = D (D F) 0+(a:ℂ)*D (D f) 0^2 := by
  have g0 : D f 0 = 1 := by rw [D,dslope_same,f1]
  have r1 : Set.EqOn (E 1 (D f)) (fun z => D f z*P z) U := by
    intro z hz
    change E 1 (D f) z = D f z * P z
    by_cases hn : z = 0
    · rw [hn,e0,p0,g0]
    apply mul_left_cancel₀ hn
    rw [← dEuler hf hz,eq z hz,← mul_assoc,peel,f0,sub_zero]
  have r2 : Set.EqOn (fun z => F z*P z) (fun z => P z*P z+(a:ℂ)*E 0 P z) U := by
    intro z hz
    change F z*P z = P z*P z+(a:ℂ)*E 0 P z
    rw [eF z hz,add_mul,mul_assoc,div_mul_cancel₀ _ (pn z hz)]
  have h1 := dEq r1 origin
  have h2 := dEq (dEq r1) origin
  rw [e1 _ (holo hf), prod (holo hf) hp origin] at h1
  dsimp only at h1
  rw [g0,p0] at h1
  rw [e2 _ (holo hf), prod2 (holo hf) hp,g0,p0] at h2
  have hp2 : DifferentiableOn ℂ (fun z => P z*P z) U := hp.mul hp
  have el := eH 0 hp
  have l1 := linear (fun z => P z*P z) _ (a:ℂ) hp2 el
  have l2 := linear (D (fun z => P z*P z)) _ (a:ℂ) (holo hp2) (holo el)
  have q1 := dEq r2 origin
  have q2 := dEq (dEq r2) origin
  rw [prod hF hp origin,l1 origin] at q1
  rw [prod2 hF hp,dEq l1 origin,l2 origin] at q2
  dsimp only at q1 q2
  rw [prod hp hp origin, e1 _ hp] at q1
  dsimp only at q1
  rw [p0,F0] at q1
  rw [prod2 hp hp,e2 _ hp,p0,F0] at q2
  have b1 : D P 0 = D (D f) 0 := by linear_combination -h1
  have b2 : D (D P) 0 = 2*D (D (D f)) 0-D (D f) 0^2 := by
    rw [b1] at h2
    linear_combination -h2
  rw [b1] at q1 q2
  rw [b2] at q2
  have c1 : (1+(a:ℂ))*D (D f) 0 = D F 0 := by linear_combination -q1
  refine ⟨c1,?_⟩
  rw [← c1] at q2
  linear_combination -q2

theorem coeffsOf {a d : ℝ} (hd : d < 1) {f G : ℂ → ℂ} (hc : Class a d f) (g0 : G 0 = 1)
    (h : ∀ z ∈ U, z ≠ 0 → J a f z = G z) :
    (1+(a:ℂ))*D (D f) 0 = D G 0 ∧
    (1+2*(a:ℂ))*(2*D (D (D f)) 0-D (D f) 0^2) = D (D G) 0+(a:ℂ)*D (D f) 0^2 := by
  obtain ⟨P,F,hp,hF,p0,F0,pn,eq,eF,_,eJ⟩ := data hd hc
  have e : Set.EqOn F G U := by
    intro z hz
    by_cases nz : z = 0
    · rw [nz,F0,g0]
    rw [eJ z hz nz,h z hz nz]
  have := coeffs hc.1 hc.2.1 hc.2.2.1 hp hF p0 F0 pn eq eF
  rwa [dEq e origin,dEq (dEq e) origin] at this

/-- Cayley transform relative to the half-plane `Re > d`. -/
theorem cay {d : ℝ} (hd : d < 1) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (F0 : F 0 = 1)
    (pos : ∀ z ∈ U, d < (F z).re) :
    ∃ w : ℂ → ℂ, disk w ∧ w 0 = 0 ∧ ∀ z ∈ U, F z-1 = w z*(F z+(1-2*(d:ℂ))) := by
  have dn : (1-(d:ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hd).ne'
  let G := fun z => (F z-d)/(1-(d:ℂ))
  have hG : DifferentiableOn ℂ G U := (hF.sub_const _).div_const _
  have gp : ∀ z ∈ U, 0 < (G z).re := by
    intro z hz
    have : G z = (((1-d)⁻¹:ℝ):ℂ)*(F z-d) := by
      simp only [G]; push_cast; rw [div_eq_inv_mul]
    rw [this,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr hd)) (sub_pos.mpr (pos z hz))
  let w := fun z => (G z-1)/(G z+1)
  have hw : disk w :=
    ⟨(hG.sub_const _).div (hG.add_const _) (fun z hz => (cayley _ (gp z hz)).1),
      fun z hz => (cayley _ (gp z hz)).2⟩
  refine ⟨w,hw,by simp [w,G,F0,div_self dn],?_⟩
  intro z hz
  have h1 := (cayley _ (gp z hz)).1
  have : w z*(G z+1) = G z-1 := div_mul_cancel₀ _ h1
  have hg : G z*(1-(d:ℂ)) = F z-d := div_mul_cancel₀ _ dn
  have e1 : F z = G z*(1-(d:ℂ))+d := by linear_combination -hg
  rw [e1]
  linear_combination -(1-(d:ℂ))*this

/-- Coefficients of a normalised function with real part above `d`. -/
theorem pairW {d : ℝ} (hd : d < 1) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (F0 : F 0 = 1)
    (pos : ∀ z ∈ U, d < (F z).re) :
    ∃ w : ℂ → ℂ, disk w ∧ w 0 = 0 ∧ (∀ z ∈ U, F z-1 = w z*(F z+(1-2*(d:ℂ)))) ∧
      ‖D w 0‖ ≤ 1 ∧ ‖D (D w) 0‖ ≤ 1-‖D w 0‖^2 ∧ D F 0 = 2*(1-(d:ℂ))*D w 0 ∧
      D (D F) 0 = 2*(1-(d:ℂ))*(D (D w) 0+D w 0^2) := by
  obtain ⟨w,hw,w0,ew⟩ := cay hd hF F0 pos
  let R := fun z => F z+(1-2*(d:ℂ))
  have hR : DifferentiableOn ℂ R U := hF.add_const _
  have dR : Set.EqOn (D R) (D F) U := by
    apply extend (holo hR) (holo hF)
    intro z _
    rw [peel,peel]
    unfold R
    ring
  have rel : Set.EqOn (D F) (fun z => D w z*R z) U := by
    apply extend (holo hF) ((holo hw.1).mul hR)
    intro z hz
    rw [peel,Pi.mul_apply,← mul_assoc,peel,w0,sub_zero,F0]
    exact ew z hz
  have hg := schwarz hw w0
  obtain ⟨h,hh,e⟩ := step hg
  have R0 : R 0 = 2*(1-(d:ℂ)) := by simp only [R,F0]; ring
  have q1 := rel origin
  dsimp only at q1
  rw [R0] at q1
  have q2 := dEq rel origin
  rw [prod (holo hw.1) hR origin] at q2
  dsimp only at q2
  rw [R0,dR origin,q1] at q2
  refine ⟨w,hw,w0,ew,hg.2 0 origin,?_,by linear_combination q1,by linear_combination q2⟩
  rw [e 0 origin,Complex.conj_mul',norm_mul]
  have n1 : ‖(1:ℂ)-(‖D w 0‖:ℂ)^2‖ = 1-‖D w 0‖^2 := by
    have : (1:ℂ)-(‖D w 0‖:ℂ)^2 = ((1-‖D w 0‖^2:ℝ):ℂ) := by push_cast; ring
    rw [this,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    nlinarith [hg.2 0 origin,norm_nonneg (D w 0)]
  rw [n1]
  exact mul_le_of_le_one_left (by nlinarith [hg.2 0 origin,norm_nonneg (D w 0)]) (hh.2 0 origin)

theorem pair {d : ℝ} (hd : d < 1) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (F0 : F 0 = 1)
    (pos : ∀ z ∈ U, d < (F z).re) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1-‖x‖^2 ∧ D F 0 = 2*(1-(d:ℂ))*x ∧
      D (D F) 0 = 2*(1-(d:ℂ))*(y+x^2) := by
  obtain ⟨w,_,_,_,h⟩ := pairW hd hF F0 pos
  exact ⟨_,_,h⟩

/-- Coefficient body of `Class a d`. -/
theorem body {a d : ℝ} (hd : d < 1) {f : ℂ → ℂ} (hc : Class a d f) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1-‖x‖^2 ∧ (1+(a:ℂ))*D (D f) 0 = 2*(1-(d:ℂ))*x ∧
      (1+2*(a:ℂ))*(2*D (D (D f)) 0-D (D f) 0^2) =
        2*(1-(d:ℂ))*(y+x^2)+(a:ℂ)*D (D f) 0^2 := by
  obtain ⟨P,F,hp,hF,p0,F0,pn,eq,eF,pos,_⟩ := data hd hc
  obtain ⟨x,y,hx,hy,h1,h2⟩ := pair hd hF F0 pos
  obtain ⟨c1,c2⟩ := coeffs hc.1 hc.2.1 hc.2.2.1 hp hF p0 F0 pn eq eF
  exact ⟨x,y,hx,hy,c1.trans h1,by rw [c2,h2]⟩

/-- Miller, Mocanu, Reade: every class with `d = 0` consists of starlike functions. -/
theorem inclusion {a : ℝ} {f : ℂ → ℂ} (hc : Class a 0 f) : Class 0 0 f := by
  obtain ⟨P,F,hp,hF,p0,F0,pn,eq,eF,pos,_⟩ := data one_pos hc
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,fun z hz nz => ⟨(hc.2.2.2.2 z hz nz).1,?_⟩⟩
  have h : J 0 f z = P z := by
    unfold J
    rw [eq z hz,mul_div_cancel_left₀ _ (hc.2.2.2.2 z hz nz).1]
    simp
  rw [h]
  clear h nz
  revert z
  intro w hw
  by_contra! bad
  have cont : ContinuousOn (fun z => (P z).re) U :=
    Complex.continuous_re.comp_continuousOn hp.continuousOn
  obtain ⟨z,hz,nz,h0,hm⟩ := first cont (by simp [p0]) w hw bad
  have im := contact P z (hp.differentiableAt (isOpen_ball.mem_nhds hz)) h0 hm
  have := pos z hz
  rw [eF z hz,Complex.add_re,Complex.re_ofReal_mul,h0,E,zero_mul,zero_add,zero_add,
    Complex.div_re (z * deriv P z) (P z),h0,im] at this
  simp at this

theorem starBody {a : ℝ} {f : ℂ → ℂ} (hc : Class a 0 f) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1-‖x‖^2 ∧ D (D f) 0 = 2*x ∧ D (D (D f)) 0 = y+3*x^2 := by
  obtain ⟨x,y,hx,hy,h1,h2⟩ := body one_pos (inclusion hc)
  simp only [Complex.ofReal_zero,add_zero,mul_zero,sub_zero,mul_one,one_mul,zero_mul] at h1 h2
  refine ⟨x,y,hx,hy,h1,?_⟩
  rw [h1] at h2
  linear_combination h2/2

/-! Solving the linear equation for `Q = 1/P`. -/

def k (b : ℝ) (n : ℕ) := b/((n:ℝ)+1-b)
def g (b : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  -(k b n:ℂ)*a n*z^(n+1)
def dg (b : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  -(k b n:ℂ)*a n*((n:ℂ)+1)*z^n

theorem factors {b : ℝ} (hu : b < 1) (n : ℕ) :
    |k b n| * ((n:ℝ)+1) ≤ |b|/(1-b)+|b| := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 < (n:ℝ)+1-b := by linarith
  have h1 : 0 < 1-b := by linarith
  unfold k
  rw [abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp]
  have e : (|b|/(1-b)+|b|)*((n:ℝ)+1-b) = |b| * ((n+1-b)/(1-b)+(n+1-b)) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
  rcases le_total 0 b with h|h
  · have : (n:ℝ)+1 ≤ (n+1-b)/(1-b) := by
      rw [le_div_iff₀ h1]
      nlinarith
    linarith
  · have : 0 ≤ (n+1-b)/(1-b) := by positivity
    linarith

theorem term {b : ℝ} (hu : b < 1) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (g b a n) (dg b a n z) z ∧
    z*dg b a n z = (b:ℂ)*(g b a n z-z*(a n*z^n)) := by
  constructor
  · have h := (hasDerivAt_pow (n+1) z).const_mul (-(k b n:ℂ)*a n)
    unfold g
    simpa [dg,mul_assoc] using h
  have hp : 0 < (n:ℝ)+1-b := by linarith [show 0 ≤ (n:ℝ) by positivity]
  have hn : (n:ℂ)+1-(b:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold g dg k
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem bound {b R : ℝ} (hu : b < 1) (a : ℕ → ℂ) (n : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ R) : ‖dg b a n z‖ ≤ (|b|/(1-b)+|b|)*(‖a n‖*R^n) := by
  have ku := factors hu n
  unfold dg
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    norm_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show (0:ℝ) < n+1 by positivity)]
  have hp := pow_le_pow_left₀ (norm_nonneg z) hz n
  calc |k b n| * ‖a n‖*((n:ℝ)+1)*‖z‖^n = (|k b n| * ((n:ℝ)+1))*(‖a n‖*‖z‖^n) := by ring
    _ ≤ _ := by gcongr

theorem solve {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G U) (hg0 : G 0 = 1)
    {b : ℝ} (hu : b < 1) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U ∧ R 0 = 1 ∧
    ∀ z ∈ U, z*deriv R z = (b:ℂ)*(R z-G z) := by
  obtain ⟨a,h⟩ := series (holo hg)
  let S := fun z => ∑' n, g b a n z
  let V := fun z => ∑' n, dg b a n z
  have init : S 0 = 0 := by simp [S,g]
  have ds : ∀ z ∈ U, HasDerivAt S (V z) z ∧
      Summable (fun n => dg b a n z) := by
    intro z hz
    obtain ⟨R,hr,hr1⟩ := exists_between (mem_ball_zero_iff.mp hz)
    have rp := lt_of_le_of_lt (norm_nonneg z) hr
    have hr' : (R:ℂ) ∈ U := mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]; exact hr1)
    have sm : Summable (fun n => (|b|/(1-b)+|b|)*(‖a n‖*R^n)) := by
      apply Summable.mul_left
      simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
        using (h R hr').summable.norm
    refine ⟨?_,Summable.of_norm_bounded sm (fun n => bound hu a n z hr.le)⟩
    apply hasDerivAt_tsum_of_isPreconnected (g := g b a) (g' := dg b a)
      sm (isOpen_ball (x := (0:ℂ)) (ε := R)) (convex_ball _ _).isPreconnected
      (fun n y _ => (term hu a n y).1)
      (fun n y hy => bound hu a n y (mem_ball_zero_iff.mp hy).le)
      (mem_ball_self rp) _ (mem_ball_zero_iff.mpr hr)
    simp [g]
  refine ⟨fun z => 1+S z,fun z hz =>
    ((ds z hz).1.const_add 1).differentiableAt.differentiableWithinAt, by simp [init], ?_⟩
  intro z hz
  rw [((ds z hz).1.const_add 1).deriv]
  have sub := peel G z
  rw [hg0] at sub
  rw [show 1+S z-G z = S z-z*D G z by rw [sub]; ring]
  have zsum := (h z hz).mul_left z
  have lhs : HasSum (fun n => z*dg b a n z) (z*V z) := (ds z hz).2.hasSum.mul_left z
  by_cases hb : b = 0
  · subst b
    have z0 : ∀ n, z*dg 0 a n z = 0 := fun n => by simp [dg,k]
    simp only [z0] at lhs
    rw [Complex.ofReal_zero,zero_mul]
    exact lhs.unique hasSum_zero
  have bc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have gs : Summable (fun n => g b a n z) := by
    have : (fun n => g b a n z) = fun n => (b:ℂ)⁻¹*(z*dg b a n z)+z*(a n*z^n) := by
      funext n
      rw [(term hu a n z).2]
      field_simp
      ring
    rw [this]
    exact (lhs.summable.mul_left _).add zsum.summable
  have rel := ((show HasSum (fun n => g b a n z) (S z) from gs.hasSum).sub zsum).mul_left (b:ℂ)
  apply HasSum.unique _ rel
  exact lhs.congr_fun (fun n => (term hu a n z).2.symm)

/-- For `a > 0` or `a < -1` the equation has an analytic solution. -/
theorem equation {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (f0 : F 0 = 1)
    {a : ℝ} (ha : a < -1 ∨ 0 < a) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q U ∧ Q 0 = 1 ∧
      ∀ z ∈ U, (a:ℂ)*(z*deriv Q z) = 1-F z*Q z := by
  have an : a ≠ 0 := by rintro rfl; rcases ha with h|h <;> linarith
  let b := -1/a
  have hu : b < 1 := by
    unfold b
    rcases ha with h|h
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · exact (div_neg_of_neg_of_pos (by norm_num) h).trans one_pos
  have ab : (a:ℂ)*(b:ℂ) = -1 := by
    rw [← Complex.ofReal_mul]; unfold b; rw [mul_div_cancel₀ _ an]; simp
  obtain ⟨B,hB,b0,db⟩ := primitive hf f0 b
  have hG : DifferentiableOn ℂ (fun z => Complex.exp (-B z)) U := hB.neg.cexp
  obtain ⟨R,hR,r0,dr⟩ := solve hG (by simp [b0]) hu
  refine ⟨fun z => Complex.exp (B z)*R z, hB.cexp.mul hR, by simp [b0,r0], ?_⟩
  intro z hz
  have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hd := (((hB.differentiableAt n).hasDerivAt.cexp).mul
    (hR.differentiableAt n).hasDerivAt).deriv
  change (a:ℂ)*(z*deriv ((fun z => Complex.exp (B z))*R) z) = 1-F z*(Complex.exp (B z)*R z)
  rw [hd]
  have inv : Complex.exp (B z)*Complex.exp (-B z) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  linear_combination (a:ℂ)*Complex.exp (B z)*R z*(db z hz) + (a:ℂ)*Complex.exp (B z)*(dr z hz) -
    (a:ℂ)*(b:ℂ)*inv + (Complex.exp (B z)*R z*F z-1)*ab

/-! Building the function from `P = z f'/f`. -/

theorem build {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P U) (p0 : P 0 = 1)
    (pn : ∀ z ∈ U, P z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z ∈ U, deriv f z ≠ 0) ∧ (∀ z ∈ U, z ≠ 0 → f z ≠ 0) ∧
      ∀ z ∈ U, z*deriv f z = f z*P z := by
  obtain ⟨B,hB,b0,db⟩ := primitive hP p0 1
  let f := fun z => z*Complex.exp (B z)
  have df : ∀ z ∈ U, deriv f z = Complex.exp (B z)*P z := by
    intro z hz
    have h := ((hasDerivAt_id' z).mul
      (hB.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv
    have d := db z hz
    rw [Complex.ofReal_one,one_mul] at d
    exact h.trans (by linear_combination Complex.exp (B z)*d)
  refine ⟨f,differentiableOn_id.mul hB.cexp,by simp [f],by rw [df 0 origin,b0,p0]; simp,
    fun z hz => (df z hz).symm ▸ mul_ne_zero (Complex.exp_ne_zero _) (pn z hz),
    fun z _ hn => mul_ne_zero hn (Complex.exp_ne_zero _),?_⟩
  intro z hz
  rw [df z hz,← mul_assoc]

theorem make {a d : ℝ} {P G : ℂ → ℂ} (hP : DifferentiableOn ℂ P U) (p0 : P 0 = 1)
    (pn : ∀ z ∈ U, P z ≠ 0)
    (e : ∀ z ∈ U, z ≠ 0 → P z+(a:ℂ)*(z*deriv P z/P z) = G z)
    (pos : ∀ z ∈ U, d < (G z).re) :
    ∃ f : ℂ → ℂ, Class a d f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = G z := by
  obtain ⟨f,hf,f0,f1,dn,fn,rel⟩ := build hP p0 pn
  have m : ∀ z ∈ U, z ≠ 0 → J a f z = G z := fun z hz nz =>
    (rewriteJ hf hP rel hz nz (dn z hz) (fn z hz nz)).trans (e z hz nz)
  exact ⟨f,⟨hf,f0,f1,dn,fun z hz nz => ⟨fn z hz nz,by rw [m z hz nz]; exact pos z hz⟩⟩,m⟩

theorem ofQ {a d : ℝ} {Q G : ℂ → ℂ} (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (qn : ∀ z ∈ U, Q z ≠ 0) (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv Q z) = 1-G z*Q z)
    (pos : ∀ z ∈ U, d < (G z).re) :
    ∃ f : ℂ → ℂ, Class a d f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = G z := by
  apply make (P := fun z => (Q z)⁻¹) (hq.inv qn) (by simp [q0])
    (fun z hz => inv_ne_zero (qn z hz)) _ pos
  intro z hz _
  have he := ((hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv (qn z hz)).deriv
  have pq : deriv (fun z => (Q z)⁻¹) z = -deriv Q z/Q z^2 := he
  rw [pq]
  have h := qn z hz
  have := eq z hz
  field_simp
  linear_combination -this

theorem zeroCase {d : ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (g0 : G 0 = 1)
    (hd : 0 ≤ d) (pos : ∀ z ∈ U, d < (G z).re) :
    ∃ f : ℂ → ℂ, Class 0 d f ∧ ∀ z ∈ U, z ≠ 0 → J 0 f z = G z := by
  apply make hG g0 _ (by simp) pos
  intro z hz h
  have := pos z hz
  rw [h,Complex.zero_re] at this
  linarith

/-! Boundary contact. -/

/-- If `Re Q` is not positive, `Q` has a zero of least modulus. -/
theorem zero {a : ℝ} {Q F : ℂ → ℂ}
    (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv Q z) = 1-F z*Q z)
    (fp : ∀ z ∈ U, 0 < (F z).re) (v : ℂ) (hv : v ∈ U) (bad : (Q v).re ≤ 0) :
    ∃ z ∈ U, z ≠ 0 ∧ Q z = 0 ∧ ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → 0 ≤ (Q v).re := by
  obtain ⟨z,hz,nz,zero,small⟩ := first
    (p := fun x => (Q x).re) (Complex.continuous_re.comp_continuousOn hq.continuousOn)
    (by simp [q0]) v hv bad
  have hd := hq.differentiableAt (isOpen_ball.mem_nhds hz)
  have im := contact Q z hd zero small
  have h := congrArg Complex.im (eq z hz)
  rw [Complex.im_ofReal_mul,im,mul_zero,Complex.sub_im,Complex.one_im,Complex.mul_im,zero,
    mul_zero,add_zero,zero_sub,zero_eq_neg] at h
  exact ⟨z,hz,nz,Complex.ext zero ((mul_eq_zero.mp h).resolve_left (fp z hz).ne'),small⟩

def V (Q : ℂ → ℂ) (z x : ℂ) := (1-Q (x*z))/(1+Q (x*z))

theorem vdisk {Q : ℂ → ℂ} (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1) {z : ℂ} (hz : z ∈ U)
    (small : ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → 0 ≤ (Q v).re) : disk (V Q z) ∧ V Q z 0 = 0 := by
  have sub : Set.MapsTo (fun x : ℂ => x*z) U U := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp hx).le).trans_lt
      (mem_ball_zero_iff.mp hz)
  have hf : DifferentiableOn ℂ (fun x => Q (x*z)) U := hq.comp (differentiableOn_id.mul_const z) sub
  have sm : ∀ x ∈ U, 0 ≤ (Q (x*z)).re := by
    intro x hx
    apply small
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le
  have ne : ∀ x ∈ U, 1+Q (x*z) ≠ 0 := by
    intro x hx h
    have re := congrArg Complex.re h
    simp at re
    linarith [sm x hx]
  refine ⟨⟨((differentiableOn_const _).sub hf).div ((differentiableOn_const _).add hf) ne,?_⟩,
    by simp [V,q0]⟩
  intro x hx
  unfold V
  rw [norm_div,div_le_one (norm_pos_iff.mpr (ne x hx))]
  have id : ‖1+Q (x*z)‖^2-‖1-Q (x*z)‖^2 = 4*(Q (x*z)).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  nlinarith [sm x hx,norm_nonneg (1+Q (x*z)),norm_nonneg (1-Q (x*z))]

theorem vcontact {a : ℝ} (ha : a ≠ 0) {Q : ℂ → ℂ} (hq : DifferentiableOn ℂ Q U)
    {z x : ℂ} (hx : x ≠ 0) (hz : x*z ∈ U) (h0 : Q (x*z) = 0)
    (hd : (a:ℂ)*(x*z*deriv Q (x*z)) = 1) :
    V Q z x = 1 ∧ HasDerivAt (V Q z) (((-2/a:ℝ):ℂ)/x) x := by
  refine ⟨by simp [V,h0],?_⟩
  have h : HasDerivAt Q (deriv Q (x*z)) (x*z) :=
    (hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have fd := h.comp x ((hasDerivAt_id' x).mul_const z)
  have := ((hasDerivAt_const x (1:ℂ)).sub fd).div ((hasDerivAt_const x (1:ℂ)).add fd)
    (by simp [h0])
  have ac : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  convert this using 1
  · funext y; rfl
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,h0]
  push_cast
  field_simp
  linear_combination 2*hd

/-- Julia's inequality with a remainder. -/
theorem julia (w : ℂ → ℂ) (hw : disk w) (w0 : w 0 = 0) (w1 : w 1 = 1)
    (b : ℝ) (hd : HasDerivAt w (b:ℂ) 1) :
    1+(1-‖D w 0‖)/(1+‖D w 0‖)/4 ≤ b := by
  have hg := schwarz hw w0
  obtain ⟨h,hh,e⟩ := step hg
  set c := ‖D w 0‖ with hc
  have c0 : 0 ≤ c := norm_nonneg _
  have c1 : c ≤ 1 := hg.2 0 origin
  have ha : HasDerivAt w (b:ℂ) ((1:ℝ):ℂ) := by simpa using hd
  have he := ha.real_of_complex
  rw [Complex.ofReal_re] at he
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp he).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1/2 : ℝ)<1 by norm_num))] with s hs hp
  change s < 1 at hs
  change 1/2 < s at hp
  have es : ‖(s:ℂ)‖ = s := by simp [abs_of_pos (show 0 < s by linarith)]
  have su : (s:ℂ) ∈ U := mem_ball_zero_iff.mpr (es.trans_lt hs)
  set G := ‖D w s‖ with hG
  have g0 : 0 ≤ G := norm_nonneg _
  have g1 : G ≤ 1 := hg.2 s su
  have key : (1-s^2)*(1-c) ≤ 2*(1+c)*(1-G) := by
    rcases c1.eq_or_lt with c1|c1
    · rw [c1]; nlinarith
    let N := ‖1-conj (D w 0)*D w s‖
    have n0 : 1-c ≤ N := by
      have h1 := norm_sub_norm_le (1:ℂ) (conj (D w 0)*D w s)
      rw [norm_one,norm_mul,RCLike.norm_conj] at h1
      have : ‖D w 0‖*‖D w s‖ ≤ c := mul_le_of_le_one_right c0 g1
      change 1-c ≤ N
      linarith
    have id := diskIdentity (D w 0) (D w s)
    have q := peel (D w) s
    rw [e s su] at q
    have qn : ‖D w s-D w 0‖ ≤ s*N := by
      rw [← q,norm_mul,norm_mul,es]
      have := mul_le_of_le_one_left (norm_nonneg (1-conj (D w 0)*D w s)) (hh.2 s su)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have qs : ‖D w s-D w 0‖^2 ≤ s^2*N^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) qn 2
    have p1 : (1-s^2)*N^2 ≤ (1-c^2)*(1-G^2) := by
      have : N^2-‖D w s-D w 0‖^2 = (1-c^2)*(1-G^2) := id
      nlinarith
    have p2 : (1-s^2)*(1-c)^2 ≤ (1-s^2)*N^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) n0 2) (by nlinarith)
    have p3 : (1-c)*((1-s^2)*(1-c)) ≤ (1-c)*((1+c)*(1-G^2)) := by nlinarith
    have p4 := le_of_mul_le_mul_left p3 (by linarith)
    have p5 : (1+c)*(1-G^2) ≤ (1+c)*(2*(1-G)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-G)]) (by linarith)
    linarith
  have wb : (w s).re ≤ s*G := by
    apply (Complex.re_le_norm _).trans
    have h := peel w s
    rw [w0,sub_zero] at h
    rw [← h,norm_mul,es]
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hs)).mpr
  simp only [Complex.ofReal_one,w1,Complex.one_re]
  have k0 : 0 ≤ (1-c)/(1+c) := div_nonneg (by linarith) (by linarith)
  have kk : (1-s^2)*((1-c)/(1+c)) ≤ 2*(1-G) := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  set κ := (1-c)/(1+c)
  have : (1-s)*κ ≤ 2*(1-G) := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ s by linarith)) k0]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ s-1/2 by linarith)) k0]

/-- Every admissible right-hand side is reached when `a ≤ -2` or `a > 0`. -/
theorem positive {a : ℝ} (ha : a ≤ -2 ∨ 0 < a) {Q F : ℂ → ℂ}
    (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv Q z) = 1-F z*Q z)
    (fp : ∀ z ∈ U, 0 < (F z).re) : ∀ z ∈ U, 0 < (Q z).re := by
  intro v hv
  by_contra! bad
  have an : a ≠ 0 := by rintro rfl; rcases ha with h|h <;> linarith
  obtain ⟨z,hz,nz,h0,small⟩ := zero hq q0 eq fp v hv bad
  obtain ⟨hw,w0⟩ := vdisk hq q0 hz small
  have dz : (a:ℂ)*(1*z*deriv Q (1*z)) = 1 := by rw [one_mul,eq z hz,h0]; ring
  obtain ⟨w1,wd⟩ := vcontact an hq one_ne_zero (by rwa [one_mul]) (by rwa [one_mul]) dz
  rw [div_one] at wd
  have j := julia _ hw w0 w1 _ wd
  have hB : -2/a ≤ 1 := by
    rcases ha with h|h
    · rw [div_le_one_of_neg (by linarith)]; exact h
    · exact (div_neg_of_neg_of_pos (by norm_num) h).le.trans zero_le_one
  have hg := schwarz hw w0
  have c1 : ‖D (V Q z) 0‖ = 1 := by
    apply le_antisymm (hg.2 0 origin)
    by_contra! lt
    have : 0 < (1-‖D (V Q z) 0‖)/(1+‖D (V Q z) 0‖) :=
      div_pos (by linarith) (by linarith [norm_nonneg (D (V Q z) 0)])
    linarith
  set c := D (V Q z) 0 with hc
  have hm : IsMaxOn (norm ∘ D (V Q z)) U 0 := fun x hx => (hg.2 x hx).trans_eq c1.symm
  have ec := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected isOpen_ball hg.1 origin hm
  have ex : ∀ x ∈ U, Q (x*z)*(1+c*x) = 1-c*x := by
    intro x hx
    have h1 := peel (V Q z) x
    rw [w0,sub_zero,show D (V Q z) x = c from ec hx] at h1
    have ne : 1+Q (x*z) ≠ 0 := by
      intro h
      have re := congrArg Complex.re h
      have := small (x*z) (by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le)
      simp at re
      linarith
    unfold V at h1
    rw [eq_div_iff ne] at h1
    linear_combination h1
  let y : ℂ := -conj c
  have cy : c*y = -1 := by
    unfold y
    rw [mul_neg,Complex.mul_conj',c1]; simp
  have yz : y*z ∈ U := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    unfold y
    rw [norm_neg,RCLike.norm_conj,c1,one_mul]
    exact mem_ball_zero_iff.mp hz
  have cont : ContinuousAt (fun t : ℝ => Q ((t:ℂ)*y*z)*(1-t)) 1 := by
    have h1 : ContinuousAt Q (((1:ℝ):ℂ)*y*z) := by
      rw [Complex.ofReal_one,one_mul]
      exact (hq.differentiableAt (isOpen_ball.mem_nhds yz)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (t:ℂ)*y*z) 1 := by fun_prop
    have h3 : ContinuousAt (fun t : ℝ => (1:ℂ)-t) 1 := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)*y*z) h1 h2).mul h3
  have l1 : Tendsto (fun t : ℝ => Q ((t:ℂ)*y*z)*(1-t)) (𝓝[<] 1) (𝓝 0) := by
    have := cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  have l2 : Tendsto (fun t : ℝ => (1:ℂ)+t) (𝓝[<] 1) (𝓝 (1+(1:ℝ))) := by
    have : ContinuousAt (fun t : ℝ => (1:ℂ)+t) 1 := by fun_prop
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have ev : (fun t : ℝ => Q ((t:ℂ)*y*z)*(1-t)) =ᶠ[𝓝[<] 1] (fun t : ℝ => (1:ℂ)+t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht tp
    change t < 1 at ht
    change 0 < t at tp
    have tu : (t:ℂ)*y ∈ U := by
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      unfold y
      rw [norm_neg,RCLike.norm_conj,c1,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
      exact ht
    have := ex _ tu
    linear_combination this-(Q ((t:ℂ)*y*z)+1)*t*cy
  have := tendsto_nhds_unique (l1.congr' ev) l2
  norm_num at this

/-- The image theorem, existence half. -/
theorem realize {a : ℝ} (ha : a ≤ -2 ∨ 0 ≤ a) (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F U)
    (f0 : F 0 = 1) (fp : ∀ z ∈ U, 0 < (F z).re) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = F z := by
  rcases eq_or_ne a 0 with rfl|an
  · exact zeroCase hf f0 le_rfl fp
  have ha' : a ≤ -2 ∨ 0 < a := ha.imp_right (fun h => lt_of_le_of_ne h an.symm)
  obtain ⟨Q,hq,q0,eq⟩ := equation hf f0 (a := a) (ha'.imp_left (fun h => by linarith))
  have qp := positive ha' hq q0 eq fp
  exact ofQ hq q0 (fun z hz h => by have := qp z hz; simp [h] at this) eq fp

/-! The test functions `T c`, `|c| ≤ 1`. -/

def T (c : ℝ) (z : ℂ) := (1+2*(c:ℂ)*z+z^2)/(1-z^2)

theorem sqden {z : ℂ} (hz : z ∈ U) : 1-z^2 ≠ 0 := by
  rw [show 1-z^2 = (1-z)*(1+z) by ring]
  exact mul_ne_zero (den hz).1 (den hz).2

theorem quot (p q r : ℂ) : DifferentiableOn ℂ (fun z => (p+q*z+r*z^2)/(1-z^2)) U := by
  have top : DifferentiableOn ℂ (fun z : ℂ => p+q*z+r*z^2) U := by fun_prop
  have bot : DifferentiableOn ℂ (fun z : ℂ => 1-z^2) U := by fun_prop
  exact top.div bot (fun _ hz => sqden hz)

theorem tH (c : ℝ) : DifferentiableOn ℂ (T c) U := by
  have h := quot 1 (2*(c:ℂ)) 1
  simp only [one_mul] at h
  exact h

theorem t0 (c : ℝ) : T c 0 = 1 := by simp [T]

theorem negU {z : ℂ} (hz : z ∈ U) : -z ∈ U :=
  mem_ball_zero_iff.mpr (by rw [norm_neg]; exact mem_ball_zero_iff.mp hz)

theorem tPos {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) (z : ℂ) (hz : z ∈ U) : 0 < (T c z).re := by
  have e : T c z = (((1+c)/2:ℝ):ℂ)*L z+(((1-c)/2:ℝ):ℂ)*L (-z) := by
    obtain ⟨n,m⟩ := den hz
    have := sqden hz
    unfold T L
    rw [show 1 - -z = 1+z by ring,show 1 + -z = 1-z by ring]
    push_cast
    field_simp
    ring
  rw [e,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have p1 := lPos z hz
  have p2 := lPos (-z) (negU hz)
  rcases h0.eq_or_lt with h|h
  · rw [← h]; norm_num; exact p2
  have := mul_pos (show 0 < (1+c)/2 by linarith) p1
  have := mul_nonneg (show 0 ≤ (1-c)/2 by linarith) p2.le
  linarith

theorem tJets (c : ℝ) : D (T c) 0 = 2*(c:ℂ) ∧ D (D (T c)) 0 = 2 := by
  let S := fun z : ℂ => (2*(c:ℂ)+2*z)/(1-z^2)
  let R := fun z : ℂ => (2+2*(c:ℂ)*z)/(1-z^2)
  have hS : DifferentiableOn ℂ S U := by
    have h := quot (2*(c:ℂ)) 2 0
    simp only [zero_mul,add_zero] at h
    exact h
  have hR : DifferentiableOn ℂ R U := by
    have h := quot 2 (2*(c:ℂ)) 0
    simp only [zero_mul,add_zero] at h
    exact h
  have e : Set.EqOn (D (T c)) S U := by
    apply extend (holo (tH c)) hS
    intro z hz
    have := sqden hz
    rw [peel,t0]
    unfold T S
    field_simp
    ring
  have s0 : S 0 = 2*(c:ℂ) := by simp [S]
  have e' : Set.EqOn (D S) R U := by
    apply extend (holo hS) hR
    intro z hz
    have := sqden hz
    rw [peel,s0]
    unfold S R
    field_simp
    ring
  exact ⟨(e origin).trans s0,((dEq e origin).trans (e' origin)).trans (by simp [R])⟩

/-- **Image theorem.** Every normalised function with positive real part is `J a f` for some
`a`-convex `f` exactly when `a ≤ -2` or `a ≥ 0`. -/
theorem image (a : ℝ) :
    (∀ F : ℂ → ℂ, DifferentiableOn ℂ F U → F 0 = 1 → (∀ z ∈ U, 0 < (F z).re) →
      ∃ f : ℂ → ℂ, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = F z) ↔ a ≤ -2 ∨ 0 ≤ a := by
  refine ⟨fun h => ?_,fun ha F h1 h2 h3 => realize ha F h1 h2 h3⟩
  by_contra! hn
  obtain ⟨lo,hi⟩ := hn
  obtain ⟨f,hc,hj⟩ := h (T 1) (tH 1) (t0 1) (tPos (by norm_num) le_rfl)
  obtain ⟨c1,_⟩ := coeffsOf one_pos hc (t0 1) hj
  obtain ⟨x,y,hx,_,h2,_⟩ := starBody hc
  rw [h2,(tJets 1).1] at c1
  have : (((1+a:ℝ)):ℂ)*x = 1 := by push_cast; push_cast at c1; linear_combination c1/2
  have n := congrArg norm this
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_one] at n
  have : |1+a| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  nlinarith [abs_nonneg (1+a),norm_nonneg x]

/-! Comparison on the real axis. -/

theorem euler {b x : ℝ} (hb : b < 1) (hx : 0 < x) (m m' : ℝ → ℝ) (m0 : m 0 = 0)
    (hm : ∀ y ∈ Set.Icc 0 x, HasDerivAt m (m' y) y)
    (ge : ∀ y ∈ Set.Icc 0 x, b*m y ≤ y*m' y) : 0 ≤ m x := by
  let l := fun y : ℝ => m y*y^(-b)
  have dl : ∀ y ∈ Set.Ioc 0 x, HasDerivAt l (m' y*y^(-b)+m y*(-b*y^(-b-1))) y := by
    intro y hy
    exact (hm y ⟨hy.1.le,hy.2⟩).mul (Real.hasDerivAt_rpow_const (Or.inl hy.1.ne'))
  have mono : MonotoneOn l (Set.Ioc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 x)
      (fun y hy => (dl y hy).continuousAt.continuousWithinAt)
    · intro y hy
      rw [interior_Ioc] at hy
      exact (dl y ⟨hy.1,hy.2.le⟩).differentiableAt.differentiableWithinAt
    intro y hy
    rw [interior_Ioc] at hy
    rw [(dl y ⟨hy.1,hy.2.le⟩).deriv]
    have p : 0 < y^(-b-1) := Real.rpow_pos_of_pos hy.1 _
    have e : y^(-b) = y^(-b-1)*y := by
      rw [← Real.rpow_add_one hy.1.ne']; ring_nf
    rw [e]
    have := ge y ⟨hy.1.le,hy.2.le⟩
    nlinarith
  have lim : Tendsto l (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_left_right.mp (hm 0 ⟨le_rfl,hx.le⟩)).2
    have h2 : Tendsto (fun y : ℝ => y^(1-b)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1-b) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    apply h3.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    rw [slope_def_field,m0,sub_zero,sub_zero,show (1-b) = -b+1 by ring,Real.rpow_add_one hy.ne']
    unfold l
    field_simp
  have lx : 0 ≤ l x := by
    apply le_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT hx] with y hy
    exact mono hy ⟨hx,le_rfl⟩ hy.2
  have p : 0 < x^(-b) := Real.rpow_pos_of_pos hx _
  exact nonneg_of_mul_nonneg_left lx p

theorem realpos {a γ x : ℝ} (ha : a < -1) (hγ : 1+a ≤ γ) (hx : 0 < x) (h1 : x < 1)
    (u u' : ℝ → ℝ) (u0 : u 0 = 1) (hu : ∀ y ∈ Set.Icc 0 x, HasDerivAt u (u' y) y)
    (eq : ∀ y ∈ Set.Icc 0 x, a*(y*u' y) = 1-(1+2*γ*y+y^2)/(1-y^2)*u y) : 0 < u x := by
  have an : a ≠ 0 := by linarith
  let v := fun y : ℝ => (1-y)/(1+y)
  let β := fun y : ℝ => a⁻¹*(-(1+γ)*Real.log (1-y)-(1-γ)*Real.log (1+y))
  let K := fun y : ℝ => Real.exp (β y)
  let m := fun y => (u y-v y)*K y
  let m' := fun y => (u' y-(-2/(1+y)^2))*K y+(u y-v y)*(K y*(a⁻¹*((2*γ+2*y)/(1-y^2))))
  have key := euler (b := -a⁻¹) (x := x) (by
      rw [neg_lt,← inv_neg_one]; exact (inv_lt_inv_of_neg (by norm_num) (by linarith)).mpr ha)
    hx m m' (by simp [m,u0,v])
  have res : 0 ≤ m x := by
    apply key
    · intro y hy
      have p1 : 0 < 1-y := by linarith [hy.2]
      have p2 : 0 < 1+y := by linarith [hy.1]
      have dv : HasDerivAt v (-2/(1+y)^2) y := by
        have := ((hasDerivAt_id' y).const_sub 1).div ((hasDerivAt_id' y).const_add 1) p2.ne'
        apply this.congr_deriv
        ring
      have dβ : HasDerivAt β (a⁻¹*((2*γ+2*y)/(1-y^2))) y := by
        have h := ((((hasDerivAt_id' y).const_sub 1).log p1.ne').const_mul (-(1+γ))).sub
          ((((hasDerivAt_id' y).const_add 1).log p2.ne').const_mul (1-γ))
        apply (h.const_mul a⁻¹).congr_deriv
        have : 1-y^2 ≠ 0 := by rw [show 1-y^2 = (1-y)*(1+y) by ring]; positivity
        congr 1
        field_simp
        ring
      exact ((hu y hy).sub dv).mul dβ.exp
    · intro y hy
      have p1 : 0 < 1-y := by linarith [hy.2]
      have p2 : 0 < 1+y := by linarith [hy.1]
      have p3 : 0 < 1-y^2 := by rw [show 1-y^2 = (1-y)*(1+y) by ring]; positivity
      have kp : 0 < K y := Real.exp_pos _
      have e := eq y hy
      have id : y*m' y+a⁻¹*m y = (-a⁻¹)*(K y*(2*(γ-(1+a))*y/(1-y^2)*v y)) := by
        have e' : y*u' y = a⁻¹*(1-(1+2*γ*y+y^2)/(1-y^2)*u y) := by
          rw [← e]; field_simp
        have : y*m' y = (y*u' y)*K y+2*y/(1+y)^2*K y+
          y*((u y-v y)*(K y*(a⁻¹*((2*γ+2*y)/(1-y^2))))) := by
          simp only [m']; ring
        rw [this,e']
        simp only [m,v]
        generalize K y = κ
        generalize u y = t
        rw [show 1-y^2 = (1-y)*(1+y) by ring]
        field_simp
        ring
      have : 0 ≤ (-a⁻¹)*(K y*(2*(γ-(1+a))*y/(1-y^2)*v y)) := by
        have : 0 ≤ -a⁻¹ := by rw [← inv_neg]; exact inv_nonneg.mpr (by linarith)
        have : 0 ≤ γ-(1+a) := by linarith
        have := hy.1
        have : 0 ≤ v y := div_nonneg p1.le p2.le
        positivity
      linarith
  have kp : 0 < K x := Real.exp_pos _
  have := nonneg_of_mul_nonneg_left res kp
  have vp : 0 < v x := div_pos (by linarith) (by linarith)
  linarith

/-! Two zeros on one circle. -/

theorem schwarzPick {g : ℂ → ℂ} (hg : disk g) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    (1-‖a‖^2)*(1-‖b‖^2)*‖1-conj (g a)*g b‖^2 ≤
      (1-‖g a‖^2)*(1-‖g b‖^2)*‖1-conj a*b‖^2 := by
  have a1 := mem_ball_zero_iff.mp ha
  have b1 := mem_ball_zero_iff.mp hb
  have cz : ∀ z ∈ U, 1+conj a*z ≠ 0 := by
    intro z hz h
    have : ‖conj a*z‖ < 1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans_lt a1
    rw [show conj a*z = -1 by linear_combination h,norm_neg,norm_one] at this
    exact lt_irrefl _ this
  have ap : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  let p := fun z : ℂ => (z+a)/(1+conj a*z)
  have pU : Set.MapsTo p U U := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    unfold p
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (cz z hz))]
    have id := diskIdentity (-a) z
    rw [map_neg,neg_mul,sub_neg_eq_add,sub_neg_eq_add,norm_neg] at id
    have z1 := mem_ball_zero_iff.mp hz
    have : 0 < (1-‖a‖^2)*(1-‖z‖^2) := mul_pos ap (by nlinarith [norm_nonneg z])
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hp : DifferentiableOn ℂ p U := by
    have top : DifferentiableOn ℂ (fun z : ℂ => z+a) U := by fun_prop
    have bot : DifferentiableOn ℂ (fun z : ℂ => 1+conj a*z) U := by fun_prop
    exact top.div bot cz
  have hG : disk (g ∘ p) := ⟨hg.1.comp hp pU,fun z hz => hg.2 _ (pU hz)⟩
  have n2 : 1-conj a*b ≠ 0 := by
    have := cz (-b) (negU hb)
    rwa [mul_neg,← sub_eq_add_neg] at this
  let c := (b-a)/(1-conj a*b)
  have hN : 0 < ‖1-conj a*b‖^2 := by positivity
  have cid : (1-‖c‖^2)*‖1-conj a*b‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
    rw [← diskIdentity a b]
    unfold c
    rw [norm_div,div_pow,sub_mul,div_mul_cancel₀ _ hN.ne',one_mul]
  have cU : c ∈ U := by
    apply mem_ball_zero_iff.mpr
    have : 0 < (1-‖a‖^2)*(1-‖b‖^2) := mul_pos ap (by nlinarith [norm_nonneg b])
    rw [← cid] at this
    have := (pos_iff_pos_of_mul_pos this).mpr hN
    nlinarith [norm_nonneg c]
  have aa : 1-conj a*a ≠ 0 := by
    rw [Complex.conj_mul']; exact_mod_cast ap.ne'
  have pc : p c = b := by
    have h1 : 1+conj a*c ≠ 0 := cz c cU
    unfold p
    rw [div_eq_iff h1]
    have hc : c*(1-conj a*b) = b-a := div_mul_cancel₀ _ n2
    apply mul_right_cancel₀ n2
    linear_combination (1-b*conj a)*hc
  have p0 : p 0 = a := by simp [p]
  obtain ⟨h,hh,e⟩ := step hG
  have q := peel (g ∘ p) c
  rw [e c cU,Function.comp_apply,Function.comp_apply,pc,p0] at q
  have qn : ‖g b-g a‖ ≤ ‖c‖*‖1-conj (g a)*g b‖ := by
    rw [← q,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hh.2 c cU)) (norm_nonneg _)
  have qs := pow_le_pow_left₀ (norm_nonneg _) qn 2
  rw [mul_pow] at qs
  have id := diskIdentity (g a) (g b)
  rw [← cid,← id]
  nlinarith

theorem ray {w : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {b : ℝ} (w1 : w ζ = 1)
    (hd : HasDerivAt w ((b:ℂ)/ζ) ζ) :
    Tendsto (fun r : ℝ => (1-‖w (r*ζ)‖^2/r^2)/(1-r)) (𝓝[<] 1) (𝓝 (2*b-2)) := by
  have zn : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; norm_num)
  have h1 : HasDerivAt (fun r : ℂ => r*ζ) ζ ((1:ℝ):ℂ) := by
    simpa using (hasDerivAt_id' ((1:ℝ):ℂ)).mul_const ζ
  have h2 : HasDerivAt w ((b:ℂ)/ζ) (((1:ℝ):ℂ)*ζ) := by simpa using hd
  have h3 : HasDerivAt (fun r : ℂ => w (r*ζ)) (b:ℂ) ((1:ℝ):ℂ) := by
    have := h2.comp ((1:ℝ):ℂ) h1
    rwa [div_mul_cancel₀ _ zn] at this
  have re : HasDerivAt (fun r : ℝ => (w (r*ζ)).re) b 1 := by
    simpa using h3.real_of_complex
  have im : HasDerivAt (fun r : ℝ => (w (r*ζ)).im) 0 1 := by
    have h4 : HasDerivAt (fun r : ℂ => -Complex.I*w (r*ζ)) (-Complex.I*(b:ℂ)) ((1:ℝ):ℂ) :=
      h3.const_mul _
    simpa using h4.real_of_complex
  have sq : HasDerivAt (fun r : ℝ => 1-((w (r*ζ)).re^2+(w (r*ζ)).im^2)/r^2) (-(2*b-2)) 1 := by
    have := (((re.pow 2).add (im.pow 2)).div ((hasDerivAt_id' (1:ℝ)).pow 2) (by norm_num)).const_sub 1
    apply this.congr_deriv
    simp [w1]
  have s := (hasDerivAt_iff_tendsto_slope_left_right.mp sq).1.neg
  rw [neg_neg] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change r < 1 at hr
  have : ‖w (r*ζ)‖^2 = (w (r*ζ)).re^2+(w (r*ζ)).im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  rw [this,slope_def_field]
  have n1 : r-1 ≠ 0 := by linarith
  have n2 : 1-r ≠ 0 := by linarith
  simp [w1]
  rw [neg_div',div_eq_div_iff n1 n2]
  ring

theorem twoContacts {w : ℂ → ℂ} (hw : disk w) (w0 : w 0 = 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (ne : ζ ≠ 1) {b : ℝ} (hb : 1 ≤ b) (w1 : w 1 = 1) (wz : w ζ = 1)
    (d1 : HasDerivAt w (b:ℂ) 1) (dz : HasDerivAt w ((b:ℂ)/ζ) ζ) : 2 ≤ b := by
  have zn : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; norm_num)
  have hg := schwarz hw w0
  have l1 := ray (ζ := 1) norm_one w1 (by simpa using d1)
  have l2 := ray hζ wz dz
  have cw1 : Tendsto (fun r : ℝ => w (r*1)) (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt w (((1:ℝ):ℂ)*1) := by simpa using d1.continuousAt
    have h2 : ContinuousAt (fun r : ℝ => (r:ℂ)*1) 1 := by fun_prop
    have := (ContinuousAt.comp (f := fun r : ℝ => (r:ℂ)*1) h h2).tendsto
    simp only [Function.comp_def] at this
    rw [Complex.ofReal_one,one_mul,w1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have cwz : Tendsto (fun r : ℝ => w (r*ζ)) (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt w (((1:ℝ):ℂ)*ζ) := by simpa using dz.continuousAt
    have h2 : ContinuousAt (fun r : ℝ => (r:ℂ)*ζ) 1 := by fun_prop
    have := (ContinuousAt.comp (f := fun r : ℝ => (r:ℂ)*ζ) h h2).tendsto
    simp only [Function.comp_def] at this
    rw [Complex.ofReal_one,one_mul,wz] at this
    exact this.mono_left nhdsWithin_le_nhds
  have rr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have : ContinuousAt (fun r : ℝ => (r:ℂ)) 1 := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have rs : Tendsto (fun r : ℝ => (1+r)^2) (𝓝[<] 1) (𝓝 ((1+1)^2)) := by
    have : ContinuousAt (fun r : ℝ => (1+r)^2) 1 := by fun_prop
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have left : Tendsto (fun r : ℝ => (1+r)^2*‖1-conj (w (r*1)/r)*(w (r*ζ)/(r*ζ))‖^2) (𝓝[<] 1)
      (𝓝 ((1+1)^2*‖1-conj ((1:ℂ)/1)*(1/(1*ζ))‖^2)) := by
    apply rs.mul
    apply Tendsto.pow
    apply Tendsto.norm
    apply Tendsto.const_sub
    exact ((Complex.continuous_conj.tendsto _).comp (cw1.div rr one_ne_zero)).mul
      (cwz.div (rr.mul_const ζ) (by simpa using zn))
  have right : Tendsto (fun r : ℝ => (1-‖w (r*1)‖^2/r^2)/(1-r)*((1-‖w (r*ζ)‖^2/r^2)/(1-r))*
      ‖1-(r:ℂ)*(r*ζ)‖^2) (𝓝[<] 1) (𝓝 ((2*b-2)*(2*b-2)*‖1-(1:ℂ)*(1*ζ)‖^2)) := by
    apply (l1.mul l2).mul
    apply Tendsto.pow
    apply Tendsto.norm
    apply Tendsto.const_sub
    exact rr.mul (rr.mul_const ζ)
  have cmp := le_of_tendsto_of_tendsto left right (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr rp
    change r < 1 at hr
    change 0 < r at rp
    have rn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
    have nr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    have nz : ‖(r:ℂ)*ζ‖ = r := by rw [norm_mul,nr,hζ,mul_one]
    have u1 : (r:ℂ) ∈ U := mem_ball_zero_iff.mpr (nr.trans_lt hr)
    have u2 : (r:ℂ)*ζ ∈ U := mem_ball_zero_iff.mpr (nz.trans_lt hr)
    have sp := schwarzPick hg u1 u2
    have g1 : D w r = w (r*1)/r := by
      rw [mul_one,eq_div_iff rn,mul_comm,peel,w0,sub_zero]
    have g2 : D w (r*ζ) = w (r*ζ)/(r*ζ) := by
      rw [eq_div_iff (mul_ne_zero rn zn),mul_comm,peel,w0,sub_zero]
    rw [g1,g2,nr,nz,norm_div,norm_div,nr,nz,Complex.conj_ofReal,div_pow,div_pow] at sp
    have p1 : 0 < 1-r := by linarith
    have p2 : 0 < (1-r)^2 := by positivity
    rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (mul_pos p1 p1)]
    calc _ = (1-r^2)*(1-r^2)*‖1-conj (w (r*1)/r)*(w (r*ζ)/(r*ζ))‖^2 := by ring
      _ ≤ _ := sp)
  have e1 : ‖1-conj ((1:ℂ)/1)*(1/(1*ζ))‖ = ‖1-(1:ℂ)*(1*ζ)‖ := by
    simp only [div_one,map_one,one_mul]
    rw [show 1-1/ζ = (ζ-1)/ζ by field_simp,norm_div,hζ,div_one,norm_sub_rev]
  rw [e1] at cmp
  have np : 0 < ‖1-(1:ℂ)*(1*ζ)‖^2 := by
    have : 1-(1:ℂ)*(1*ζ) ≠ 0 := by simpa using sub_ne_zero.mpr ne.symm
    positivity
  have := le_of_mul_le_mul_right cmp np
  nlinarith

theorem conjU {z : ℂ} (hz : z ∈ U) : conj z ∈ U :=
  mem_ball_zero_iff.mpr (by rw [RCLike.norm_conj]; exact mem_ball_zero_iff.mp hz)

theorem conjDer {Q : ℂ → ℂ} (hq : DifferentiableOn ℂ Q U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun x => conj (Q (conj x))) (conj (deriv Q (conj z))) z := by
  have h := (hasDerivAt_iff_tendsto_slope.mp
    (hq.differentiableAt (isOpen_ball.mem_nhds (conjU hz))).hasDerivAt)
  rw [hasDerivAt_iff_tendsto_slope]
  have m : Tendsto (fun x : ℂ => conj x) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun e => hx ((starRingEnd ℂ).injective e)
  apply ((Complex.continuous_conj.tendsto _).comp (h.comp m)).congr
  intro x
  simp [slope_def_field]

theorem tReal (c y : ℝ) : T c (y:ℂ) = (((1+2*c*y+y^2)/(1-y^2):ℝ):ℂ) := by
  unfold T; push_cast; ring

/-- For `-2 < a < -1` the extremal right-hand sides are still reached. -/
theorem inner {a c : ℝ} (lo : -2 < a) (hi : a < -1) (h1 : c ≤ -(1+a)) (h2 : 1+a ≤ c) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = T c z := by
  have an : a ≠ 0 := by linarith
  have tp := tPos (c := c) (by linarith) (by linarith)
  obtain ⟨Q₀,hq₀,q₀,eq₀⟩ := equation (tH c) (t0 c) (Or.inl hi)
  let Q := fun z => (Q₀ z+conj (Q₀ (conj z)))/2
  have dQ : ∀ z ∈ U, HasDerivAt Q ((deriv Q₀ z+conj (deriv Q₀ (conj z)))/2) z := by
    intro z hz
    exact (((hq₀.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).add
      (conjDer hq₀ hz)).div_const 2
  have hq : DifferentiableOn ℂ Q U := fun z hz => (dQ z hz).differentiableAt.differentiableWithinAt
  have q0 : Q 0 = 1 := by simp [Q,q₀]
  have tc : ∀ z, T c (conj z) = conj (T c z) := by
    intro z
    have two : conj (2:ℂ) = 2 := by simpa using Complex.conj_ofReal 2
    simp [T,two]
  have eq : ∀ z ∈ U, (a:ℂ)*(z*deriv Q z) = 1-T c z*Q z := by
    intro z hz
    have e1 := eq₀ z hz
    have e2 := congrArg conj (eq₀ (conj z) (conjU hz))
    simp only [map_mul,map_sub,map_one,Complex.conj_ofReal,Complex.conj_conj,tc] at e2
    rw [(dQ z hz).deriv]
    simp only [Q]
    linear_combination e1/2+e2/2
  have symm : ∀ z, Q (conj z) = conj (Q z) := by
    intro z
    have two : conj (2:ℂ) = 2 := by simpa using Complex.conj_ofReal 2
    simp only [Q,map_div₀,map_add,Complex.conj_conj,two]
    rw [add_comm]
  have qp : ∀ z ∈ U, 0 < (Q z).re := by
    intro v hv
    by_contra! bad
    obtain ⟨z,hz,nz,h0,small⟩ := zero hq q0 eq tp v hv bad
    by_cases re : conj z = z
    · -- a real zero contradicts the comparison
      obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp re
      have xn : x ≠ 0 := by rintro rfl; exact nz (by simp)
      have x1 : |x| < 1 := by simpa using mem_ball_zero_iff.mp hz
      obtain ⟨σ,hσ,hx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ*|x| = x := by
        rcases lt_or_gt_of_ne xn with h|h
        · exact ⟨-1,Or.inr rfl,by rw [abs_of_neg h]; ring⟩
        · exact ⟨1,Or.inl rfl,by rw [abs_of_pos h]; ring⟩
      have ss : σ^2 = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
      have sU : ∀ y ∈ Set.Icc 0 |x|, ((σ*y:ℝ):ℂ) ∈ U := by
        intro y hy
        apply mem_ball_zero_iff.mpr
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
        have : |σ| = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
        rw [this,one_mul,abs_of_nonneg hy.1]
        exact hy.2.trans_lt x1
      have := realpos (a := a) (γ := σ*c) (x := |x|) hi
        (by rcases hσ with h|h <;> rw [h] <;> linarith) (abs_pos.mpr xn) x1
        (fun y => (Q ((σ*y:ℝ):ℂ)).re) (fun y => (deriv Q ((σ*y:ℝ):ℂ)*σ).re) (by simp [q0])
        (by
          intro y hy
          have h := (hq.differentiableAt (isOpen_ball.mem_nhds (sU y hy))).hasDerivAt
          have h3 : HasDerivAt (fun t : ℂ => (σ:ℂ)*t) (σ:ℂ) (y:ℂ) := by
            simpa using (hasDerivAt_id' (y:ℂ)).const_mul (σ:ℂ)
          have h' : HasDerivAt Q (deriv Q ((σ*y:ℝ):ℂ)) ((σ:ℂ)*(y:ℂ)) := by
            rw [← Complex.ofReal_mul]; exact h
          have := (h'.comp (y:ℂ) h3).real_of_complex
          simpa using this)
        (by
          intro y hy
          have h := congrArg Complex.re (eq _ (sU y hy))
          rw [tReal,Complex.re_ofReal_mul,Complex.sub_re,Complex.re_ofReal_mul,
            Complex.re_ofReal_mul,Complex.one_re] at h
          rw [Complex.re_mul_ofReal]
          have e : (1+2*(σ*c)*y+y^2)/(1-y^2) = (1+2*c*(σ*y)+(σ*y)^2)/(1-(σ*y)^2) := by
            rw [mul_pow,ss,one_mul]; ring_nf
          rw [e,← h]
          ring)
      simp only [hx,h0,Complex.zero_re] at this
      exact lt_irrefl _ this
    · -- two conjugate zeros contradict the two-point Schwarz-Pick inequality
      obtain ⟨hw,w0⟩ := vdisk hq q0 hz small
      have cz : conj z ∈ U := conjU hz
      have hc0 : Q (conj z) = 0 := by rw [symm,h0,map_zero]
      let ζ := conj z/z
      have ζz : ζ*z = conj z := div_mul_cancel₀ _ nz
      have nζ : ‖ζ‖ = 1 := by
        unfold ζ
        rw [norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr nz)]
      have ζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [nζ]; norm_num)
      have ζ1 : ζ ≠ 1 := by
        intro h
        rw [h,one_mul] at ζz
        exact re ζz.symm
      have d1 : (a:ℂ)*(1*z*deriv Q (1*z)) = 1 := by rw [one_mul,eq z hz,h0]; ring
      have d2 : (a:ℂ)*(ζ*z*deriv Q (ζ*z)) = 1 := by rw [ζz,eq _ cz,hc0]; ring
      obtain ⟨w1,wd⟩ := vcontact an hq one_ne_zero (by rwa [one_mul]) (by rwa [one_mul]) d1
      obtain ⟨w2,wd2⟩ := vcontact an hq ζ0 (by rwa [ζz]) (by rwa [ζz]) d2
      rw [div_one] at wd
      have := twoContacts hw w0 nζ ζ1 (by
        rw [one_le_div_of_neg (by linarith)]; linarith) w1 w2 wd wd2
      rw [le_div_iff_of_neg (by linarith)] at this
      linarith
  exact ofQ hq q0 (fun z hz h => by have := qp z hz; simp [h] at this) eq tp

theorem attain {a c : ℝ} (ha : a < -1) (h0 : 0 ≤ c) (h1 : c ≤ 1) (h2 : c ≤ -(1+a)) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ (1+(a:ℂ))*D (D f) 0 = 2*(c:ℂ) ∧
      (1+2*(a:ℂ))*(2*D (D (D f)) 0-D (D f) 0^2) = 2+(a:ℂ)*D (D f) 0^2 := by
  have : ∃ f : ℂ → ℂ, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = T c z := by
    rcases le_or_gt a (-2) with h|h
    · exact realize (Or.inl h) _ (tH c) (t0 c) (tPos (by linarith) h1)
    · exact inner h ha h2 (by linarith)
  obtain ⟨f,hc,hj⟩ := this
  obtain ⟨c1,c2⟩ := coeffsOf one_pos hc (t0 c) hj
  rw [(tJets c).1] at c1
  rw [(tJets c).2] at c2
  exact ⟨f,hc,c1,c2⟩

/-! The Koebe function and its square-root transform. -/

theorem fromP {a : ℝ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P U) (p0 : P 0 = 1)
    (pp : ∀ z ∈ U, 0 < (P z).re)
    (pos : ∀ z ∈ U, 0 < (P z+(a:ℂ)*(z*deriv P z/P z)).re) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ D (D f) 0 = D P 0 ∧
      2*D (D (D f)) 0-D (D f) 0^2 = D (D P) 0 := by
  have pn : ∀ z ∈ U, P z ≠ 0 := fun z hz h => by have := pp z hz; simp [h] at this
  obtain ⟨f,hf,f0,f1,dn,fn,rel⟩ := build hP p0 pn
  have hc : Class a 0 f := ⟨hf,f0,f1,dn,fun z hz nz => ⟨fn z hz nz,by
    rw [rewriteJ hf hP rel hz nz (dn z hz) (fn z hz nz)]; exact pos z hz⟩⟩
  have h : ∀ z ∈ U, z ≠ 0 → J 0 f z = P z := by
    intro z hz nz
    rw [rewriteJ hf hP rel hz nz (dn z hz) (fn z hz nz)]
    simp
  obtain ⟨c1,c2⟩ := coeffsOf one_pos (inclusion hc) p0 h
  simp only [Complex.ofReal_zero,add_zero,mul_zero,one_mul,zero_mul] at c1 c2
  exact ⟨f,hc,c1,c2⟩

theorem lInv {z : ℂ} (hz : z ∈ U) : z*deriv L z/L z = (L z-L (-z))/2 := by
  obtain ⟨n,m⟩ := den hz
  rw [(lDer hz).deriv]
  unfold L
  rw [show 1 - -z = 1+z by ring,show 1 + -z = 1-z by ring]
  field_simp
  ring

theorem koebe {a : ℝ} (lo : -2 ≤ a) (hi : a ≤ 0) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ D (D f) 0 = 2 ∧ D (D (D f)) 0 = 3 := by
  obtain ⟨f,hc,c1,c2⟩ := fromP (a := a) (P := L) lH (by simp [L]) lPos (by
    intro z hz
    have p1 := lPos z hz
    have p2 := lPos (-z) (negU hz)
    rw [lInv hz,show L z+(a:ℂ)*((L z-L (-z))/2) =
      (((1+a/2):ℝ):ℂ)*L z+((-a/2:ℝ):ℂ)*L (-z) by push_cast; ring,
      Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    rcases lo.eq_or_lt with h|h
    · rw [← h]; norm_num; exact p2
    have := mul_pos (show 0 < 1+a/2 by linarith) p1
    have := mul_nonneg (show 0 ≤ -a/2 by linarith) p2.le
    linarith)
  have e : Set.EqOn L (T 1) U := by
    intro z hz
    obtain ⟨n,m⟩ := den hz
    have := sqden hz
    unfold L T
    push_cast
    field_simp
    ring
  rw [dEq e origin,(tJets 1).1] at c1
  rw [dEq (dEq e) origin,(tJets 1).2,c1] at c2
  push_cast at c1 c2
  exact ⟨f,hc,by rw [c1]; norm_num,by linear_combination c2/2⟩

theorem sqU {z : ℂ} (hz : z ∈ U) : z^2 ∈ U := by
  have := mem_ball_zero_iff.mp hz
  exact mem_ball_zero_iff.mpr (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero)

theorem root {a : ℝ} (lo : -1 ≤ a) (hi : a ≤ 0) :
    ∃ f : ℂ → ℂ, Class a 0 f ∧ D (D f) 0 = 0 ∧ D (D (D f)) 0 = 1 := by
  have dP : ∀ z ∈ U, HasDerivAt (fun z => L (z^2)) (deriv L (z^2)*(2*z)) z := by
    intro z hz
    have h := (lH.differentiableAt (isOpen_ball.mem_nhds (sqU hz))).hasDerivAt
    have := h.comp z (hasDerivAt_pow 2 z)
    apply this.congr_deriv
    norm_num
  obtain ⟨f,hc,c1,c2⟩ := fromP (a := a) (P := fun z => L (z^2))
    (fun z hz => (dP z hz).differentiableAt.differentiableWithinAt) (by simp [L])
    (fun z hz => lPos _ (sqU hz)) (by
    intro z hz
    have p1 := lPos _ (sqU hz)
    have p2 := lPos _ (negU (sqU hz))
    have h := lInv (sqU hz)
    rw [(dP z hz).deriv,show L (z^2)+(a:ℂ)*(z*(deriv L (z^2)*(2*z))/L (z^2)) =
      (((1+a):ℝ):ℂ)*L (z^2)+((-a:ℝ):ℂ)*L (-z^2) by
        push_cast; linear_combination 2*(a:ℂ)*h,
      Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    rcases lo.eq_or_lt with h|h
    · rw [← h]; norm_num; exact p2
    have := mul_pos (show 0 < 1+a by linarith) p1
    have := mul_nonneg (show 0 ≤ -a by linarith) p2.le
    linarith)
  have e : Set.EqOn (fun z => L (z^2)) (T 0) U := by
    intro z _
    simp [L,T]
  rw [dEq e origin,(tJets 0).1] at c1
  rw [dEq (dEq e) origin,(tJets 0).2,c1] at c2
  push_cast at c1 c2
  exact ⟨f,hc,by rw [c1]; norm_num,by linear_combination c2/2⟩

/-! ## Values of coefficient functionals over actual Taylor coefficients -/

/-- All values of `|a₃ - μ a₂²|`. -/
def FS (a d : ℝ) (μ : ℂ) : Set ℝ :=
  {v | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
    Class a d f ∧ HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 3-μ*p.coeff 2^2‖}

theorem c2 {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) :
    p.coeff 2 = D (D f) 0 := taylor hp 2
theorem c3 {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) :
    p.coeff 3 = D (D (D f)) 0 := taylor hp 3

theorem hasSeries {a d : ℝ} {f : ℂ → ℂ} (hc : Class a d f) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt f p 0 :=
  hc.1.analyticOnNhd isOpen_ball 0 origin

theorem fsMem {a d : ℝ} {f : ℂ → ℂ} (hc : Class a d f) (μ : ℂ) :
    ‖D (D (D f)) 0-μ*D (D f) 0^2‖ ∈ FS a d μ := by
  obtain ⟨p,hp⟩ := hasSeries hc
  exact ⟨f,p,hc,hp,by rw [c2 hp,c3 hp]⟩

theorem convex {x y k : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1-‖x‖^2) :
    ‖y+k*x^2‖ ≤ max 1 ‖k‖ := by
  have h := norm_add_le y (k*x^2)
  rw [norm_mul,norm_pow] at h
  have x2 : ‖x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have a1 := le_max_left 1 ‖k‖
  have a2 := le_max_right 1 ‖k‖
  nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sub_nonneg.mpr a1),
    mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr a2)]

/-- The number `κ(a, μ)`. -/
def kap (a : ℝ) (μ : ℂ) : ℂ := ((a:ℂ)^2+8*a+3-4*μ*(1+2*a))/(1+a)^2

theorem fsIdentity {a : ℝ} (h1 : 1+a ≠ 0) (h2 : 1+2*a ≠ 0) (μ x y A B : ℂ)
    (e1 : (1+(a:ℂ))*A = 2*x)
    (e2 : (1+2*(a:ℂ))*(2*B-A^2) = 2*(y+x^2)+(a:ℂ)*A^2) :
    B-μ*A^2 = (y+kap a μ*x^2)/(1+2*(a:ℂ)) := by
  have n1 : 1+(a:ℂ) ≠ 0 := by exact_mod_cast h1
  have n2 : 1+2*(a:ℂ) ≠ 0 := by exact_mod_cast h2
  have hx : x = (1+(a:ℂ))*A/2 := by linear_combination -e1/2
  rw [eq_div_iff n2]
  unfold kap
  rw [hx]
  rw [hx] at e2
  field_simp
  linear_combination 2*e2

theorem normDiv (a : ℝ) (w : ℂ) : ‖w/(1+2*(a:ℂ))‖ = ‖w‖/|1+2*a| := by
  rw [norm_div,show 1+2*(a:ℂ) = ((1+2*a:ℝ):ℂ) by push_cast; ring,Complex.norm_real,
    Real.norm_eq_abs]

/-- **Fekete-Szego, `a ≤ -2`**, every complex `μ`. -/
theorem fsOuter {a : ℝ} (ha : a ≤ -2) (μ : ℂ) :
    IsGreatest (FS a 0 μ) (max 1 ‖kap a μ‖/|1+2*a|) := by
  have n1 : 1+a ≠ 0 := by linarith
  have n2 : 1+2*a ≠ 0 := by linarith
  have ap : 0 < |1+2*a| := abs_pos.mpr n2
  constructor
  · rcases max_choice 1 ‖kap a μ‖ with h|h
    · obtain ⟨f,hc,e1,e2⟩ := attain (a := a) (c := 0) (by linarith) le_rfl (by norm_num) (by linarith)
      have := fsMem hc μ
      rw [fsIdentity n1 n2 μ 0 1 _ _ (by simpa using e1) (by linear_combination e2),normDiv] at this
      rw [h]
      simpa using this
    · obtain ⟨f,hc,e1,e2⟩ := attain (a := a) (c := 1) (by linarith) (by norm_num) le_rfl (by linarith)
      have := fsMem hc μ
      rw [fsIdentity n1 n2 μ 1 0 _ _ (by simpa using e1) (by linear_combination e2),normDiv] at this
      rw [h]
      simpa using this
  rintro v ⟨f,p,hc,hp,rfl⟩
  obtain ⟨x,y,hx,hy,e1,e2⟩ := body one_pos hc
  rw [c2 hp,c3 hp,fsIdentity n1 n2 μ x y _ _ (by simpa using e1) (by simpa using e2),normDiv]
  exact div_le_div_of_nonneg_right (convex hx hy) ap.le

theorem starUpper {a : ℝ} {f : ℂ → ℂ} (hc : Class a 0 f) (μ : ℂ) :
    ‖D (D (D f)) 0-μ*D (D f) 0^2‖ ≤ max 1 ‖3-4*μ‖ := by
  obtain ⟨x,y,hx,hy,e1,e2⟩ := starBody hc
  rw [e1,e2,show y+3*x^2-μ*(2*x)^2 = y+(3-4*μ)*x^2 by ring]
  exact convex hx hy

/-- **Fekete-Szego, `-1 ≤ a ≤ 0`**, every complex `μ`: the starlike value. -/
theorem fsInner {a : ℝ} (lo : -1 ≤ a) (hi : a ≤ 0) (μ : ℂ) :
    IsGreatest (FS a 0 μ) (max 1 ‖3-4*μ‖) := by
  constructor
  · rcases max_choice 1 ‖3-4*μ‖ with h|h
    · obtain ⟨f,hc,e1,e2⟩ := root lo hi
      have := fsMem hc μ
      rw [e1,e2] at this
      rw [h]; simpa using this
    · obtain ⟨f,hc,e1,e2⟩ := koebe (a := a) (by linarith) hi
      have := fsMem hc μ
      rw [e1,e2,show (3:ℂ)-μ*2^2 = 3-4*μ by ring] at this
      rwa [h]
  rintro v ⟨f,p,hc,hp,rfl⟩
  rw [c2 hp,c3 hp]
  exact starUpper hc μ

/-- The starlike value persists on `[-2,0]` whenever `|3-4μ| ≥ 1`. -/
theorem fsKoebe {a : ℝ} (lo : -2 ≤ a) (hi : a ≤ 0) (μ : ℂ) (hμ : 1 ≤ ‖3-4*μ‖) :
    IsGreatest (FS a 0 μ) ‖3-4*μ‖ := by
  constructor
  · obtain ⟨f,hc,e1,e2⟩ := koebe lo hi
    have := fsMem hc μ
    rwa [e1,e2,show (3:ℂ)-μ*2^2 = 3-4*μ by ring] at this
  rintro v ⟨f,p,hc,hp,rfl⟩
  rw [c2 hp,c3 hp,← max_eq_right hμ]
  exact starUpper hc μ

/-- **Fekete-Szego, `-2 < a < -1`**, real `μ` with `3-4μ` below the stated threshold. -/
theorem fsMiddle {a : ℝ} (lo : -2 < a) (hi : a < -1) (μ : ℝ)
    (hμ : (3-4*μ)*(-1-2*a) ≤ 2*a^2+4*a+1) :
    IsGreatest (FS a 0 μ) (max (1/(-1-2*a)) |3-4*μ|) := by
  have n1 : 1+a ≠ 0 := by linarith
  have n2 : 1+2*a ≠ 0 := by linarith
  have ap : 0 < -1-2*a := by linarith
  have ab : |1+2*a| = -1-2*a := by rw [abs_of_neg (by linarith)]; ring
  constructor
  · rcases max_choice (1/(-1-2*a)) |3-4*μ| with h|h
    · obtain ⟨f,hc,e1,e2⟩ := attain (a := a) (c := 0) hi le_rfl (by norm_num) (by linarith)
      have := fsMem hc (μ:ℂ)
      rw [fsIdentity n1 n2 μ 0 1 _ _ (by simpa using e1) (by linear_combination e2),normDiv,ab] at this
      rw [h]
      simpa using this
    · obtain ⟨f,hc,e1,e2⟩ := koebe (a := a) lo.le (by linarith)
      have := fsMem hc (μ:ℂ)
      rw [e1,e2,show (3:ℂ)-μ*2^2 = ((3-4*μ:ℝ):ℂ) by push_cast; ring,Complex.norm_real,
        Real.norm_eq_abs] at this
      rwa [h]
  rintro v ⟨f,p,hc,hp,rfl⟩
  rw [c2 hp,c3 hp]
  obtain ⟨x,y,hx,hy,e1,e2⟩ := body one_pos hc
  obtain ⟨X,_,hX,_,e3,_⟩ := starBody hc
  simp only [Complex.ofReal_zero,sub_zero,mul_one] at e1 e2
  rw [fsIdentity n1 n2 μ x y _ _ e1 e2,normDiv,ab,div_le_iff₀ ap]
  have xX : x = ((1+a:ℝ):ℂ)*X := by
    rw [e3] at e1; push_cast; linear_combination -e1/2
  have nx : ‖x‖^2 = (1+a)^2*‖X‖^2 := by
    rw [xX,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have kx : kap a μ*x^2 = ((a^2+8*a+3-4*μ*(1+2*a):ℝ):ℂ)*X^2 := by
    have : (1+(a:ℂ)) ≠ 0 := by exact_mod_cast n1
    rw [xX]; unfold kap; push_cast; field_simp
  rw [kx]
  have h := norm_add_le y (((a^2+8*a+3-4*μ*(1+2*a):ℝ):ℂ)*X^2)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow] at h
  rw [nx] at hy
  have s1 : ‖X‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hX
  have s0 : 0 ≤ ‖X‖^2 := sq_nonneg _
  generalize ‖X‖^2 = s at *
  have m1 : 1 ≤ max (1/(-1-2*a)) |3-4*μ| * (-1-2*a) := by
    have := mul_le_mul_of_nonneg_right (le_max_left (1/(-1-2*a)) |3-4*μ|) ap.le
    rwa [div_mul_cancel₀ _ ap.ne'] at this
  have m2 : |3-4*μ| * (-1-2*a) ≤ max (1/(-1-2*a)) |3-4*μ| * (-1-2*a) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) ap.le
  generalize max (1/(-1-2*a)) |3-4*μ| * (-1-2*a) = m at *
  have goal : (1-(1+a)^2*s)+|a^2+8*a+3-4*μ*(1+2*a)| * s ≤ m := by
    rcases abs_cases (a^2+8*a+3-4*μ*(1+2*a)) with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1]
      have m3 := (mul_le_mul_of_nonneg_right (neg_abs_le (3-4*μ)) ap.le)
      have : (1-(1+a)^2*s)+(a^2+8*a+3-4*μ*(1+2*a))*s = (1-s)+s*(-(3-4*μ)*(-1-2*a)) := by ring
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr m1)]
    · rw [h1]
      have : (1-(1+a)^2*s)+(-(a^2+8*a+3-4*μ*(1+2*a)))*s =
        1+s*((3-4*μ)*(-1-2*a)-(2*a^2+4*a+1)) := by ring
      rw [this]
      nlinarith [mul_nonneg s0 (sub_nonneg.mpr hμ)]
  linarith

/-! ## The bounds of arXiv:2606.21574v2 -/

/-- Right-hand side of inequality (9) there, with `s = |a₂|`. -/
def rhs (a s : ℝ) : ℝ := 1/|1+2*a| * (1+(|1-a^2|-|1+a|^2)/4*s^2)

theorem range {a : ℝ} {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (hc : Class a 0 f)
    (hp : HasFPowerSeriesAt f p 0) : ‖p.coeff 2‖ ≤ 2 ∧ |1+a| * ‖p.coeff 2‖ ≤ 2 := by
  obtain ⟨x,y,hx,hy,e1,e2⟩ := body one_pos hc
  obtain ⟨X,_,hX,_,e3,_⟩ := starBody hc
  simp only [Complex.ofReal_zero,sub_zero,mul_one] at e1
  rw [c2 hp]
  constructor
  · rw [e3,norm_mul,Complex.norm_ofNat]; linarith
  have := congrArg norm e1
  rw [show 1+(a:ℂ) = ((1+a:ℝ):ℂ) by push_cast; ring,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat] at this
  linarith

/-- For `a < -1` inequality (9) is attained at every possible value of `|a₂|`. -/
theorem nineSharp {a s : ℝ} (ha : a < -1) (h0 : 0 ≤ s) (h1 : s ≤ 2) (h2 : |1+a| * s ≤ 2) :
    ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ), Class a 0 f ∧ HasFPowerSeriesAt f p 0 ∧
      ‖p.coeff 2‖ = s ∧ ‖p.coeff 3-p.coeff 2^2‖ = rhs a s := by
  have n1 : 1+a ≠ 0 := by linarith
  have n2 : 1+2*a ≠ 0 := by linarith
  have ab : |1+a| = -(1+a) := abs_of_neg (by linarith)
  rw [ab] at h2
  have cc : (1:ℂ)+a ≠ 0 := by exact_mod_cast n1
  have cd : (1:ℂ)+2*a ≠ 0 := by exact_mod_cast n2
  obtain ⟨f,hc,e1,e2⟩ := attain (a := a) (c := -(1+a)*s/2) ha
    (by apply div_nonneg _ zero_le_two; exact mul_nonneg (by linarith) h0) (by linarith)
    (by nlinarith)
  obtain ⟨p,hp⟩ := hasSeries hc
  have A : D (D f) 0 = ((-s:ℝ):ℂ) := by
    apply mul_left_cancel₀ cc
    rw [e1]; push_cast; ring
  have B : D (D (D f)) 0-D (D f) 0^2 = (((2-(1+a)*s^2)/(2*(1+2*a)):ℝ):ℂ) := by
    rw [A] at e2 ⊢
    push_cast at e2 ⊢
    rw [eq_div_iff (mul_ne_zero two_ne_zero cd)]
    linear_combination e2
  refine ⟨f,p,hc,hp,?_,?_⟩
  · rw [c2 hp,A,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg h0]
  rw [c2 hp,c3 hp,B,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_two]
  unfold rhs
  rw [ab,abs_of_pos (show 0 < 2-(1+a)*s^2 by nlinarith [sq_nonneg s]),
    abs_of_neg (show 1-a^2 < 0 by nlinarith)]
  field_simp
  ring

/-- For `-1 < a < 0` inequality (9) is never attained. -/
theorem nineStrict {a : ℝ} (lo : -1 < a) (hi : a < 0) (hn : a ≠ -1/2) {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hc : Class a 0 f) (hp : HasFPowerSeriesAt f p 0) :
    ‖p.coeff 3-p.coeff 2^2‖ < rhs a ‖p.coeff 2‖ := by
  have h := starUpper hc 1
  rw [c2 hp,c3 hp]
  rw [one_mul] at h
  have : ‖(3:ℂ)-4*1‖ = 1 := by norm_num
  rw [this,max_self] at h
  apply h.trans_lt
  have n2 : 1+2*a ≠ 0 := fun h => hn (by linarith)
  have p1 : 1 < 1/|1+2*a| := by
    rw [lt_div_iff₀ (abs_pos.mpr n2),one_mul,abs_lt]
    constructor <;> linarith
  unfold rhs
  rw [abs_of_pos (show 0 < 1-a^2 by nlinarith),abs_of_pos (show 0 < 1+a by linarith)]
  have : 0 ≤ (1-a^2-(1+a)^2)/4*‖D (D f) 0‖^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith

/-- First logarithmic coefficient `γ₁ = a₂/2`. -/
theorem logOne {a : ℝ} (ha : a ≤ 0) :
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      Class a 0 f ∧ HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 2/2‖}
      (if a ≤ -2 then 1/|1+a| else 1) := by
  split
  next h =>
    have n : 0 < |1+a| := abs_pos.mpr (by linarith)
    constructor
    · obtain ⟨f,hc,e1,_⟩ := attain (a := a) (c := 1) (by linarith) (by norm_num) le_rfl (by linarith)
      obtain ⟨p,hp⟩ := hasSeries hc
      refine ⟨f,p,hc,hp,?_⟩
      rw [c2 hp,div_eq_iff n.ne',norm_div,Complex.norm_ofNat]
      have := congrArg norm e1
      rw [show 1+(a:ℂ) = ((1+a:ℝ):ℂ) by push_cast; ring,norm_mul,Complex.norm_real,
        Real.norm_eq_abs] at this
      simp at this
      linarith
    rintro v ⟨f,p,hc,hp,rfl⟩
    rw [le_div_iff₀ n,norm_div,Complex.norm_ofNat]
    linarith [(range hc hp).2]
  next h =>
    constructor
    · obtain ⟨f,hc,e1,_⟩ := koebe (a := a) (by linarith) ha
      obtain ⟨p,hp⟩ := hasSeries hc
      exact ⟨f,p,hc,hp,by rw [c2 hp,e1]; norm_num⟩
    rintro v ⟨f,p,hc,hp,rfl⟩
    rw [norm_div,Complex.norm_ofNat]
    linarith [(range hc hp).1]

/-- Right-hand side of (15) there. -/
def rhsLog (a : ℝ) : ℝ := max (1/(2*|1+2*a|)) (|a^2+4*a+1|/(2*(1+a)^2*|1+2*a|))

/-- Second logarithmic coefficient `γ₂ = a₃/2-a₂²/4`: (15) is sharp for `a ≤ -2`,
and the sharp constant is `1/2` for `-2 ≤ a ≤ 0`. -/
theorem logTwo {a : ℝ} (ha : a ≤ 0) :
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      Class a 0 f ∧ HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 3/2-p.coeff 2^2/4‖}
      (if a ≤ -2 then rhsLog a else 1/2) := by
  have transfer : ∀ m : ℝ, IsGreatest (FS a 0 (1/2)) m →
      IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
        Class a 0 f ∧ HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 3/2-p.coeff 2^2/4‖} (m/2) := by
    have e : ∀ x y : ℂ, ‖x/2-y^2/4‖ = ‖x-1/2*y^2‖/2 := by
      intro x y
      rw [show x/2-y^2/4 = (x-1/2*y^2)/2 by ring,norm_div,Complex.norm_ofNat]
    rintro m ⟨⟨f,p,hc,hp,h⟩,up⟩
    refine ⟨⟨f,p,hc,hp,by rw [e,h]⟩,?_⟩
    rintro v ⟨f,p,hc,hp,rfl⟩
    rw [e]
    exact div_le_div_of_nonneg_right (up ⟨f,p,hc,hp,rfl⟩) zero_le_two
  split
  next h =>
    have t := transfer _ (fsOuter h (1/2))
    have n2 : 0 < |1+2*a| := abs_pos.mpr (by linarith)
    have n1 : 0 < (1+a)^2 := by nlinarith
    have k : ‖kap a (1/2)‖ = |a^2+4*a+1|/(1+a)^2 := by
      have : kap a (1/2) = (((a^2+4*a+1)/(1+a)^2:ℝ):ℂ) := by
        unfold kap; push_cast; ring_nf
      rw [this,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos n1]
    have e : max 1 ‖kap a (1/2)‖/|1+2*a|/2 = rhsLog a := by
      rw [k,div_div,← max_div_div_right (by positivity)]
      unfold rhsLog
      congr 1
      · rw [mul_comm]
      · rw [div_div]; ring_nf
    rwa [e] at t
  next h =>
    have := transfer _ (fsKoebe (a := a) (by linarith) ha (1/2) (by norm_num))
    have e : ‖(3:ℂ)-4*(1/2)‖ = 1 := by norm_num
    rwa [e] at this

/-- Hence (14) and (15) are not sharp for `-2 < a < 0`. -/
theorem logStrict {a : ℝ} (lo : -2 < a) (hi : a < 0) (h1 : a ≠ -1) (h2 : a ≠ -1/2) :
    1 < 1/|1+a| ∧ 1/2 < rhsLog a := by
  have n1 : 1+a ≠ 0 := fun h => h1 (by linarith)
  have n2 : 1+2*a ≠ 0 := fun h => h2 (by linarith)
  have p1 := abs_pos.mpr n1
  have p2 := abs_pos.mpr n2
  constructor
  · rw [lt_div_iff₀ p1,one_mul,abs_lt]
    constructor <;> linarith
  unfold rhsLog
  rcases lt_or_gt_of_ne h1 with h|h
  · apply lt_max_of_lt_right
    have p3 : 0 < (1+a)^2 := by positivity
    rw [lt_div_iff₀ (by positivity),abs_of_neg (show 1+2*a < 0 by linarith),
      abs_of_neg (show a^2+4*a+1 < 0 by nlinarith)]
    nlinarith [mul_pos (mul_pos_of_neg_of_neg hi hi) (show 0 < 2+a by linarith)]
  · apply lt_max_of_lt_left
    rw [lt_div_iff₀ (by positivity)]
    have : |1+2*a| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith

/-! ## The classes of Elin, Jacobzon and Tuneski: `Re J a f > (1-a)/2` -/

/-- For `a > 0` every right-hand side with real part above `(1-a)/2` is reached. -/
theorem ordered {a : ℝ} (ha : 0 < a) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (g0 : G 0 = 1)
    (pos : ∀ z ∈ U, (1-a)/2 < (G z).re) :
    ∃ f : ℂ → ℂ, Class a ((1-a)/2) f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = G z := by
  obtain ⟨Q,hq,q0,eq⟩ := equation hG g0 (Or.inr ha)
  have lt : ∀ z ∈ U, 0 < 1-‖1-Q z‖ := by
    intro v hv
    by_contra! bad
    have cont : ContinuousOn (fun z => 1-‖1-Q z‖) U :=
      continuousOn_const.sub (continuousOn_const.sub hq.continuousOn).norm
    obtain ⟨z,hz,nz,h0,small⟩ := first cont (by simp [q0]) v hv bad
    set t := 1-Q z with ht
    have tn : ‖t‖ = 1 := by linarith
    have t0 : t ≠ 0 := norm_pos_iff.mp (by rw [tn]; norm_num)
    have hd := hq.differentiableAt (isOpen_ball.mem_nhds hz)
    let w := fun x : ℂ => (1-Q (x*z))/t
    have sub : Set.MapsTo (fun x : ℂ => x*z) U U := by
      intro x hx
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp hx).le).trans_lt
        (mem_ball_zero_iff.mp hz)
    have hw : disk w := by
      refine ⟨((differentiableOn_const _).sub
        (hq.comp (differentiableOn_id.mul_const z) sub)).div_const _,?_⟩
      intro x hx
      unfold w
      rw [norm_div,tn,div_one]
      have := small (x*z) (by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le)
      linarith
    have hP : HasDerivAt (fun v => 1-(1-Q v)/t) (deriv Q z/t) z := by
      have := ((hd.hasDerivAt.const_sub 1).div_const t).const_sub 1
      apply this.congr_deriv
      ring
    have im := contact _ z hP.differentiableAt (by simp [← ht,div_self t0]) (by
      intro v hv
      have h1 := small v hv
      have h2 : ((1-Q v)/t).re ≤ 1 := by
        apply (Complex.re_le_norm _).trans
        rw [norm_div,tn,div_one]
        linarith
      rw [Complex.sub_re,Complex.one_re]
      linarith)
    rw [hP.deriv] at im
    set m : ℝ := -(z*(deriv Q z/t)).re with hm
    have zm : z*(deriv Q z/t) = ((-m:ℝ):ℂ) := by
      apply Complex.ext
      · simp [hm]
      · rw [im]; simp
    have zd : z*deriv Q z = -(m:ℂ)*t := by
      have : z*deriv Q z = z*(deriv Q z/t)*t := by field_simp
      rw [this,zm]; push_cast; ring
    have w1 : w 1 = 1 := by simp [w,← ht,div_self t0]
    have wd : HasDerivAt w (m:ℂ) 1 := by
      have h : HasDerivAt Q (deriv Q z) ((1:ℂ)*z) := by simpa using hd.hasDerivAt
      have := ((h.comp (1:ℂ) ((hasDerivAt_id' (1:ℂ)).mul_const z)).const_sub 1).div_const t
      apply this.congr_deriv
      rw [one_mul,mul_comm (deriv Q z) z,zd]
      field_simp
    have w0 : w 0 = 0 := by simp [w,q0]
    have j := julia w hw w0 w1 m wd
    have dw := (schwarz hw w0).2 0 origin
    have m1 : 1 ≤ m := by
      have : 0 ≤ (1-‖D w 0‖)/(1+‖D w 0‖) :=
        div_nonneg (by linarith) (by linarith [norm_nonneg (D w 0)])
      linarith
    have key : G z*(1-t) = 1+((a*m:ℝ):ℂ)*t := by
      have h := eq z hz
      rw [zd,show Q z = 1-t by rw [ht]; ring] at h
      push_cast
      linear_combination h
    have g := pos z hz
    have nt : t.re*t.re+t.im*t.im = 1 := by
      have := Complex.normSq_eq_norm_sq t
      rwa [tn,Complex.normSq_apply,one_pow] at this
    have am : a ≤ a*m := by nlinarith
    have kr := congrArg Complex.re key
    have ki := congrArg Complex.im key
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at kr ki
    generalize a*m = M at *
    have r1 : t.re ≤ 1 := by nlinarith [sq_nonneg t.im]
    have e : (2*(G z).re-(1-M))*(1-t.re) = 0 := by
      linear_combination (1-t.re)*kr-t.im*ki-((G z).re+M)*nt
    rcases mul_eq_zero.mp e with h|h
    · linarith
    have tr : t.re = 1 := by linarith
    have ti : t.im = 0 := by
      rw [tr] at nt
      exact mul_self_eq_zero.mp (by linarith)
    rw [tr,ti] at kr
    linarith
  apply ofQ hq q0 _ eq pos
  intro z hz h
  have := lt z hz
  rw [h,sub_zero,norm_one] at this
  linarith

/-- Upper bound of Elin, Jacobzon and Tuneski on Mocanu's line. -/
theorem ejtUpper {β : ℝ} (hβ : β < 3/2) {f : ℂ → ℂ} (hc : Class (1-β) (β/2) f) (μ : ℂ) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1-‖x‖^2 ∧ D (D f) 0 = x ∧
      D (D (D f)) 0-μ*D (D f) 0^2 = (1-μ)*x^2+(((2-β)/(6-4*β):ℝ):ℂ)*y := by
  obtain ⟨x,y,hx,hy,e1,e2⟩ := body (by linarith) hc
  have n1 : (2:ℂ)-β ≠ 0 := by exact_mod_cast (show (2:ℝ)-β ≠ 0 by linarith)
  have n2 : (6:ℂ)-4*β ≠ 0 := by exact_mod_cast (show (6:ℝ)-4*β ≠ 0 by linarith)
  push_cast at e1 e2
  have A : D (D f) 0 = x := by
    apply mul_left_cancel₀ n1
    linear_combination e1
  refine ⟨x,y,hx,hy,A,?_⟩
  rw [A] at e2 ⊢
  have B : D (D (D f)) 0-x^2 = ((2:ℂ)-β)/(6-4*β)*y := by
    rw [div_mul_eq_mul_div,eq_div_iff n2]
    linear_combination e2
  push_cast
  linear_combination B

theorem ejtAttain {β c : ℝ} (hβ : β ≤ 1) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∃ f : ℂ → ℂ, Class (1-β) (β/2) f ∧
      (2-(β:ℂ))*D (D f) 0 = (2-(β:ℂ))*c ∧
      (3-2*(β:ℂ))*(2*D (D (D f)) 0-D (D f) 0^2) = (2-(β:ℂ))+(1-(β:ℂ))*D (D f) 0^2 := by
  have dl : β/2 < 1 := by linarith
  let G := fun z => ((β/2:ℝ):ℂ)+((1-β/2:ℝ):ℂ)*T c z
  have hG : DifferentiableOn ℂ G U := (differentiableOn_const _).add
    ((differentiableOn_const _).mul (tH c))
  have g0 : G 0 = 1 := by simp only [G,t0]; push_cast; ring
  have gp : ∀ z ∈ U, β/2 < (G z).re := by
    intro z hz
    simp only [G]
    rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
    have := mul_pos (show 0 < 1-β/2 by linarith) (tPos (by linarith) h1 z hz)
    linarith
  have : ∃ f : ℂ → ℂ, Class (1-β) (β/2) f ∧ ∀ z ∈ U, z ≠ 0 → J (1-β) f z = G z := by
    rcases hβ.eq_or_lt with h|h
    · subst h
      rw [sub_self]
      exact zeroCase hG g0 (by norm_num) gp
    · have := ordered (a := 1-β) (by linarith) hG g0 (by
        intro z hz
        have := gp z hz
        rwa [show (1-(1-β))/2 = β/2 by ring])
      rwa [show (1-(1-β))/2 = β/2 by ring] at this
  obtain ⟨f,hc,hj⟩ := this
  obtain ⟨c1,c2⟩ := coeffsOf dl hc g0 hj
  have l := linear (fun _ => ((β/2:ℝ):ℂ)) (T c) ((1-β/2:ℝ):ℂ) (differentiableOn_const _) (tH c)
  have kz : Set.EqOn (D (fun _ : ℂ => ((β/2:ℝ):ℂ))) (fun _ => 0) U := by
    apply extend (holo (differentiableOn_const _)) (differentiableOn_const _)
    intro z _
    rw [peel]; ring
  have l1 : Set.EqOn (D G) (fun z => 0+((1-β/2:ℝ):ℂ)*D (T c) z) U := by
    intro z hz
    rw [show D G z = _ from l hz]
    dsimp only
    rw [kz hz]
  have l2 := linear (fun _ => (0:ℂ)) (D (T c)) ((1-β/2:ℝ):ℂ) (differentiableOn_const _) (holo (tH c))
  have kz' : Set.EqOn (D (fun _ : ℂ => (0:ℂ))) (fun _ => 0) U := by
    apply extend (holo (differentiableOn_const _)) (differentiableOn_const _)
    intro z _
    rw [peel]; ring
  rw [l1 origin] at c1
  rw [dEq l1 origin,l2 origin] at c2
  dsimp only at c1 c2
  rw [(tJets c).1] at c1
  rw [kz' origin,(tJets c).2] at c2
  push_cast at c1 c2
  exact ⟨f,hc,by linear_combination c1,by linear_combination c2⟩

theorem ejtSharp {β : ℝ} (hβ : β ≤ 1) (μ : ℂ) :
    IsGreatest (FS (1-β) (β/2) μ) (max ((2-β)/(6-4*β)) ‖1-μ‖) := by
  have n1 : (2:ℂ)-β ≠ 0 := by exact_mod_cast (show (2:ℝ)-β ≠ 0 by linarith)
  have n2 : (3:ℂ)-2*β ≠ 0 := by exact_mod_cast (show (3:ℝ)-2*β ≠ 0 by linarith)
  have m0 : 0 < (2-β)/(6-4*β) := div_pos (by linarith) (by linarith)
  constructor
  · rcases max_choice ((2-β)/(6-4*β)) ‖1-μ‖ with h|h
    · obtain ⟨f,hc,e1,e2⟩ := ejtAttain hβ le_rfl zero_le_one
      have A : D (D f) 0 = 0 := by simpa using mul_left_cancel₀ n1 e1
      have := fsMem hc μ
      have B : D (D (D f)) 0 = (((2-β)/(6-4*β):ℝ):ℂ) := by
        rw [A] at e2
        push_cast
        rw [show (6:ℂ)-4*β = 2*(3-2*β) by ring,eq_div_iff (mul_ne_zero two_ne_zero n2)]
        linear_combination e2
      rw [A,B,show (((2-β)/(6-4*β):ℝ):ℂ)-μ*0^2 = (((2-β)/(6-4*β):ℝ):ℂ) by ring,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0] at this
      rwa [h]
    · obtain ⟨f,hc,e1,e2⟩ := ejtAttain hβ zero_le_one le_rfl
      have A : D (D f) 0 = 1 := by simpa using mul_left_cancel₀ n1 e1
      have := fsMem hc μ
      have B : D (D (D f)) 0 = 1 := by
        rw [A] at e2
        apply mul_left_cancel₀ n2
        linear_combination e2/2
      rw [A,B,one_pow,mul_one] at this
      rwa [h]
  rintro v ⟨f,p,hc,hp,rfl⟩
  obtain ⟨x,y,hx,hy,_,e⟩ := ejtUpper (by linarith) hc μ
  rw [c2 hp,c3 hp,e]
  have h := norm_add_le ((1-μ)*x^2) ((((2-β)/(6-4*β):ℝ):ℂ)*y)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0] at h
  have a1 := le_max_left ((2-β)/(6-4*β)) ‖1-μ‖
  have a2 := le_max_right ((2-β)/(6-4*β)) ‖1-μ‖
  have x2 : ‖x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sub_nonneg.mpr a1),
    mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr a2),mul_le_mul_of_nonneg_left hy m0.le]

/-- For `4/3 < β < 3/2` the bound at `μ = 1` exceeds the true supremum by a fixed amount. -/
theorem ejtGap {β : ℝ} (lo : 4/3 < β) (hi : β < 3/2) :
    (∀ v ∈ FS (1-β) (β/2) 1, v ≤ 1) ∧ 1 < (2-β)/(6-4*β) := by
  constructor
  · rintro v ⟨f,p,hc,hp,rfl⟩
    have hc' : Class (1-β) 0 f := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,fun z hz nz =>
      ⟨(hc.2.2.2.2 z hz nz).1,by linarith [(hc.2.2.2.2 z hz nz).2]⟩⟩
    have := starUpper hc' 1
    rw [c2 hp,c3 hp]
    rwa [show ‖(3:ℂ)-4*1‖ = 1 by norm_num,max_self] at this
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-! ## Higher coefficients -/

theorem holoN {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) : ∀ n, DifferentiableOn ℂ (D^[n] f) U
  | 0 => hf
  | n+1 => by rw [Function.iterate_succ_apply']; exact holo (holoN hf n)

theorem dEqN {f g : ℂ → ℂ} (e : Set.EqOn f g U) : ∀ n, Set.EqOn (D^[n] f) (D^[n] g) U
  | 0 => e
  | n+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact dEq (dEqN e n)

theorem linN {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (a : ℂ) :
    ∀ n, Set.EqOn (D^[n] (fun z => f z+a*g z)) (fun z => D^[n] f z+a*D^[n] g z) U
  | 0 => fun _ _ => rfl
  | n+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (dEq (linN hf hg a n)).trans (linear _ _ a (holoN hf n) (holoN hg n))

theorem eulerN {f : ℂ → ℂ} (m : ℂ) (hf : DifferentiableOn ℂ f U) :
    ∀ n : ℕ, Set.EqOn (D^[n] (E m f)) (E (m+n) (D^[n] f)) U
  | 0 => by simp [Set.eqOn_refl]
  | n+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := (dEq (eulerN m hf n)).trans (eShift (m+n) (holoN hf n))
    rwa [show m+((n+1:ℕ):ℂ) = m+n+1 by push_cast; ring]

theorem dConst (c : ℂ) : D (fun _ => c) = fun _ => 0 := by
  funext z
  by_cases h : z = 0
  · rw [h,D,dslope_same,deriv_const']
  apply mul_left_cancel₀ h
  rw [peel,sub_self,mul_zero]

theorem constN (c : ℂ) : ∀ n, D^[n+1] (fun _ => c) = fun _ => 0
  | 0 => dConst c
  | n+1 => by rw [Function.iterate_succ_apply',constN c n,dConst]

theorem rotN {c : ℂ} (hc : ‖c‖ = 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ n, Set.EqOn (D^[n] (fun z => f (c*z))) (fun z => c^n*D^[n] f (c*z)) U := by
  have sub : Set.MapsTo (fun z : ℂ => c*z) U U := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,hc,one_mul]
    exact mem_ball_zero_iff.mp hz
  have hcz : DifferentiableOn ℂ (fun z : ℂ => c*z) U := by fun_prop
  intro n
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (dEq ih).trans
    have h1 : DifferentiableOn ℂ (fun z => c^n*D^[n] f (c*z)) U :=
      (differentiableOn_const _).mul ((holoN hf n).comp hcz sub)
    have h2 : DifferentiableOn ℂ (fun z => c^(n+1)*D (D^[n] f) (c*z)) U :=
      (differentiableOn_const _).mul ((holo (holoN hf n)).comp hcz sub)
    apply extend (holo h1) h2
    intro z _
    have := peel (D^[n] f) (c*z)
    rw [peel,mul_zero]
    linear_combination -(c^n)*this

theorem sumN {g : ℕ → ℂ → ℂ} (hg : ∀ j, DifferentiableOn ℂ (g j) U) (n : ℕ) : ∀ m,
    DifferentiableOn ℂ (fun z => ∑ j ∈ Finset.range m, g j z) U ∧
    Set.EqOn (D^[n] (fun z => ∑ j ∈ Finset.range m, g j z))
      (fun z => ∑ j ∈ Finset.range m, D^[n] (g j) z) U
  | 0 => by
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨differentiableOn_const _,?_⟩
    cases n with
    | zero => exact fun _ _ => rfl
    | succ n => rw [constN]; exact fun _ _ => rfl
  | m+1 => by
    obtain ⟨h1,h2⟩ := sumN hg n m
    have e : (fun z => ∑ j ∈ Finset.range (m+1), g j z) =
        fun z => (∑ j ∈ Finset.range m, g j z)+1*g m z := by
      funext z; rw [Finset.sum_range_succ,one_mul]
    rw [e]
    refine ⟨h1.add ((differentiableOn_const _).mul (hg m)),?_⟩
    intro z hz
    rw [linN h1 (hg m) 1 n hz]
    dsimp only
    rw [h2 hz,Finset.sum_range_succ,one_mul]

theorem unity (n : ℕ) (hn : 1 ≤ n) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω^n = 1 ∧ ∀ k, 0 < k → k < n → ω^k ≠ 1 := by
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨Complex.exp ((2*Real.pi/n:ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _,?_,?_⟩
  · rw [← Complex.exp_natCast_mul]
    rw [show (n:ℂ)*(((2*Real.pi/n:ℝ):ℂ)*Complex.I) = 2*Real.pi*Complex.I by
      push_cast; field_simp]
    exact Complex.exp_two_pi_mul_I
  intro k h0 h1 h
  rw [← Complex.exp_natCast_mul,Complex.exp_eq_one_iff] at h
  obtain ⟨m,hm⟩ := h
  have pc : (2*Real.pi*Complex.I:ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have e : (k:ℂ) = m*n := by
    apply mul_right_cancel₀ pc
    push_cast at hm
    field_simp at hm ⊢
    linear_combination hm
  have e' : (k:ℤ) = m*n := by exact_mod_cast e
  have m0 : 0 < m := by
    by_contra! c
    have : m*(n:ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg c (by positivity)
    omega
  have : (n:ℤ) ≤ m*n := le_mul_of_one_le_left (by positivity) (by omega)
  omega

/-- Caratheodory's bound `|q_n| ≤ 2`. -/
theorem carath {Q : ℂ → ℂ} (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (pos : ∀ z ∈ U, 0 < (Q z).re) (n : ℕ) (hn : 1 ≤ n) : ‖D^[n] Q 0‖ ≤ 2 := by
  have n0 : n ≠ 0 := by omega
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast n0
  obtain ⟨ω,nω,ωn,ωk⟩ := unity n hn
  have nωj : ∀ j, ‖ω^j‖ = 1 := fun j => by rw [norm_pow,nω,one_pow]
  have sub : ∀ j, Set.MapsTo (fun z : ℂ => ω^j*z) U U := by
    intro j z hz
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,nωj,one_mul]
    exact mem_ball_zero_iff.mp hz
  let g := fun (j : ℕ) (z : ℂ) => Q (ω^j*z)
  have hg : ∀ j, DifferentiableOn ℂ (g j) U := fun j =>
    hq.comp (by fun_prop) (sub j)
  let S := fun z => ∑ j ∈ Finset.range n, g j z
  have hS : DifferentiableOn ℂ S U := (sumN hg 0 n).1
  have S0 : S 0 = n := by simp [S,g,q0]
  have Sp : ∀ z ∈ U, 0 < (S z).re := by
    intro z hz
    simp only [S,Complex.re_sum]
    exact Finset.sum_pos (fun j _ => pos _ (sub j hz)) ⟨0,Finset.mem_range.mpr hn⟩
  have coef : ∀ k, D^[k] S 0 = (∑ j ∈ Finset.range n, (ω^k)^j)*D^[k] Q 0 := by
    intro k
    rw [(sumN hg k n).2 origin,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [rotN (nωj j) hq k origin]
    dsimp only
    rw [mul_zero,← pow_mul,← pow_mul,mul_comm j k]
  have van : ∀ k, 0 < k → k < n → D^[k] S 0 = 0 := by
    intro k h1 h2
    have ne : ω^k ≠ 1 := ωk k h1 h2
    have := mul_geom_sum (ω^k) n
    rw [← pow_mul,mul_comm k n,pow_mul,ωn,one_pow,sub_self] at this
    rw [coef,(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne),zero_mul]
  have top : D^[n] S 0 = n*D^[n] Q 0 := by
    rw [coef,ωn]; simp
  let G := fun z => S z/n
  have hG : DifferentiableOn ℂ G U := hS.div_const _
  have Gp : ∀ z ∈ U, 0 < (G z).re := by
    intro z hz
    simp only [G]
    rw [Complex.div_natCast_re]
    exact div_pos (Sp z hz) nr
  let w := fun z => (G z-1)/(G z+1)
  have hw : disk w :=
    ⟨(hG.sub_const _).div (hG.add_const _) (fun z hz => (cayley _ (Gp z hz)).1),
      fun z hz => (cayley _ (Gp z hz)).2⟩
  have w0 : w 0 = 0 := by simp [w,G,S0,div_self nc]
  have rel : ∀ z ∈ U, S z-n = w z*(S z+n) := by
    intro z hz
    have h : w z*(G z+1) = G z-1 := div_mul_cancel₀ _ (cayley _ (Gp z hz)).1
    have e : S z = n*G z := by simp only [G]; field_simp
    rw [e]
    linear_combination -(n:ℂ)*h
  have hR : DifferentiableOn ℂ (fun z => S z+n) U := hS.add_const _
  have claim : ∀ k, k+1 ≤ n → disk (D^[k+1] w) ∧
      Set.EqOn (D^[k+1] S) (fun z => D^[k+1] w z*(S z+n)) U := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨schwarz hw w0,?_⟩
      apply extend (holo hS) ((holo hw.1).mul hR)
      intro z hz
      change z*D S z = z*(D w z*(S z+n))
      rw [peel,← mul_assoc,peel,w0,sub_zero,S0]
      exact rel z hz
    | succ k ih =>
      intro hk
      obtain ⟨h1,h2⟩ := ih (by omega)
      have z0 : D^[k+1] w 0 = 0 := by
        have h := h2 origin
        dsimp only at h
        rw [van (k+1) (by omega) (by omega),S0] at h
        have : (n:ℂ)+n ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero nc
        exact (mul_eq_zero.mp h.symm).resolve_right this
      rw [Function.iterate_succ_apply' D (k+1) w,Function.iterate_succ_apply' D (k+1) S]
      refine ⟨schwarz h1 z0,?_⟩
      apply extend (holo (holoN hS _)) ((holo h1.1).mul hR)
      intro z hz
      change z*D (D^[k+1] S) z = z*(D (D^[k+1] w) z*(S z+n))
      rw [peel,← mul_assoc,peel,z0,sub_zero,van (k+1) (by omega) (by omega),sub_zero]
      exact h2 hz
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨h1,h2⟩ := claim m le_rfl
  have h := h2 origin
  dsimp only at h
  rw [top,S0] at h
  have q : D^[m+1] Q 0 = 2*D^[m+1] w 0 := by
    apply mul_left_cancel₀ nc
    linear_combination h
  rw [q,norm_mul,Complex.norm_ofNat]
  linarith [h1.2 0 origin]

theorem rigid {w : ℂ → ℂ} (hw : disk w) (w0 : w 0 = 0) (w1 : D w 0 = 0) (w2 : ‖D (D w) 0‖ = 1) :
    ∀ z ∈ U, w z = D (D w) 0*z^2 := by
  have h1 := schwarz hw w0
  have h2 := schwarz h1 w1
  have hm : IsMaxOn (norm ∘ D (D w)) U 0 := fun x hx => (h2.2 x hx).trans_eq w2.symm
  have ec := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected isOpen_ball h2.1 origin hm
  intro z hz
  have a := peel w z
  have b := peel (D w) z
  rw [show D (D w) z = D (D w) 0 from ec hz,w1] at b
  rw [w0] at a
  linear_combination -a-z*b

def harm (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)

theorem harmStep (L : ℕ) (hL : 1 ≤ L) : harm L+1/2 ≤ harm (L+L) := by
  have Lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have : ∀ j, j ≤ L → harm L+j*(1/(2*(L:ℝ))) ≤ harm (L+j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have e : harm (L+(j+1)) = harm (L+j)+1/(((L+j:ℕ):ℝ)+1) := Finset.sum_range_succ _ _
      have hj' : (j:ℝ)+1 ≤ L := by exact_mod_cast hj
      have : 1/(2*(L:ℝ)) ≤ 1/(((L+j:ℕ):ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith
      rw [e]
      push_cast at this ⊢
      linarith
  have h := this L le_rfl
  rwa [show (L:ℝ)*(1/(2*(L:ℝ))) = 1/2 by field_simp] at h

theorem harmLarge (N : ℕ) (C : ℝ) : ∃ M, C < harm (N+M) := by
  have : ∀ k : ℕ, ∃ L, 1 ≤ L ∧ N ≤ L ∧ harm (N+1)+k*(1/2) ≤ harm L := by
    intro k
    induction k with
    | zero => exact ⟨N+1,by omega,by omega,by simp⟩
    | succ k ih =>
      obtain ⟨L,h1,h2,h3⟩ := ih
      refine ⟨L+L,by omega,by omega,?_⟩
      have := harmStep L h1
      push_cast
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(C-harm (N+1)))
  obtain ⟨L,_,h2,h3⟩ := this k
  exact ⟨L-N,by rw [Nat.add_sub_cancel' h2]; linarith⟩

/-- A recursion with ratio `> 1` and divergent product is unbounded. -/
theorem grow {r : ℝ} (r0 : 0 < r) (r1 : r < 1/3) (s : ℕ → ℝ) (s0 : 0 < s 0)
    (nn : ∀ m, 0 ≤ s m)
    (rec : ∀ m : ℕ, |1-2*r*(m+2)| * s (m+1) = r*(2*m+1)*s m) (bd : ∀ m, s m ≤ 2) : False := by
  have p : ∀ m, 0 < s m := by
    intro m
    induction m with
    | zero => exact s0
    | succ m ih =>
      rcases (nn (m+1)).eq_or_lt with h|h
      · have := rec m
        rw [← h,mul_zero] at this
        have : 0 < r*(2*m+1)*s m := by positivity
        linarith
      · exact h
  obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
  have rN : 1 < r*N := by rwa [div_lt_iff₀ r0,mul_comm] at hN
  let e := (1-3*r)/(2*r)
  have e0 : 0 < e := div_pos (by linarith) (by linarith)
  have stepUp : ∀ m, N ≤ m → s m*(1+e/(m+1)) ≤ s (m+1) := by
    intro m hm
    have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
    have rm : 1 < r*m := rN.trans_le (mul_le_mul_of_nonneg_left hm' r0.le)
    have q : 0 < 2*r*(m+2)-1 := by nlinarith
    have h := rec m
    rw [abs_of_neg (by linarith),neg_sub] at h
    have mp : (0:ℝ) < m+1 := by positivity
    have goal : (2*r*(m+2)-1)*(1+e/(m+1)) ≤ r*(2*m+1) := by
      have e1 : 2*r*e = 1-3*r := by unfold e; field_simp
      have : (2*r*(m+2)-1)*(1+e/(m+1)) = (2*r*(m+2)-1)+(1-3*r)-(1-2*r)*(e/(m+1)) := by
        have : 2*r*(m+1)*(e/(m+1)) = 1-3*r := by rw [← e1]; field_simp
        linear_combination this
      rw [this]
      have : 0 ≤ (1-2*r)*(e/(m+1)) := mul_nonneg (by linarith) (div_pos e0 mp).le
      linarith
    apply le_of_mul_le_mul_left _ q
    rw [h]
    nlinarith [p m]
  have mono : ∀ k, s N ≤ s (N+k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      apply ih.trans
      apply le_trans _ (stepUp (N+k) (by omega))
      have : 0 ≤ e/(((N+k:ℕ):ℝ)+1) := by positivity
      nlinarith [p (N+k)]
  have lin : ∀ k, s N+s N*e*(harm (N+k)-harm N) ≤ s (N+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := stepUp (N+k) (by omega)
      have hs : harm (N+(k+1)) = harm (N+k)+1/(((N+k:ℕ):ℝ)+1) := Finset.sum_range_succ _ _
      rw [hs]
      have : s N*(e/(((N+k:ℕ):ℝ)+1)) ≤ s (N+k)*(e/(((N+k:ℕ):ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (mono k) (by positivity)
      have e2 : s N*e*(1/(((N+k:ℕ):ℝ)+1)) = s N*(e/(((N+k:ℕ):ℝ)+1)) := by ring
      change _ ≤ s (N+k+1)
      nlinarith
  obtain ⟨M,h⟩ := harmLarge N (harm N+2/(s N*e))
  have l := lin M
  have c := mul_pos (p N) e0
  have : 2 < s N*e*(harm (N+M)-harm N) := by
    have := mul_lt_mul_of_pos_left (show 2/(s N*e) < harm (N+M)-harm N by linarith) c
    rwa [mul_div_cancel₀ _ c.ne'] at this
  linarith [bd (N+M),p N]

/-- For `1 < β < 3/2` the bound at `μ = 1` is not attained. -/
theorem ejtNot {β : ℝ} (lo : 1 < β) (hi : β < 3/2) {f : ℂ → ℂ} (hc : Class (1-β) (β/2) f) :
    ‖D (D (D f)) 0-D (D f) 0^2‖ ≠ (2-β)/(6-4*β) := by
  intro h
  have dl : β/2 < 1 := by linarith
  have m0 : 0 < (2-β)/(6-4*β) := div_pos (by linarith) (by linarith)
  have n1 : (2:ℂ)-β ≠ 0 := by exact_mod_cast (show (2:ℝ)-β ≠ 0 by linarith)
  have n2 : (6:ℂ)-4*β ≠ 0 := by exact_mod_cast (show (6:ℝ)-4*β ≠ 0 by linarith)
  obtain ⟨P,F,hp,hF,p0,F0,pn,rel,eF,pos,_⟩ := data dl hc
  obtain ⟨w,hw,w0,ew,hx,hy,f1,f2⟩ := pairW dl hF F0 pos
  obtain ⟨k1,k2⟩ := coeffs hc.1 hc.2.1 hc.2.2.1 hp hF p0 F0 pn rel eF
  rw [f1] at k1
  rw [f2] at k2
  push_cast at k1 k2
  set x := D w 0
  set y := D (D w) 0 with hyd
  have A : D (D f) 0 = x := by
    apply mul_left_cancel₀ n1
    linear_combination k1
  have B : D (D (D f)) 0-D (D f) 0^2 = (((2-β)/(6-4*β):ℝ):ℂ)*y := by
    rw [A] at k2 ⊢
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff n2]
    linear_combination k2
  rw [B,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0] at h
  have ny : ‖y‖ = 1 := by
    apply mul_left_cancel₀ m0.ne'
    rw [h,mul_one]
  have x0 : x = 0 := by
    rw [ny] at hy
    have : ‖x‖^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have wz := rigid hw w0 x0 ny
  rw [← hyd] at wz
  -- the reciprocal `Q = f/(z f')`
  have hc' : Class (1-β) 0 f := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,fun z hz nz =>
    ⟨(hc.2.2.2.2 z hz nz).1,by linarith [(hc.2.2.2.2 z hz nz).2]⟩⟩
  have st := inclusion hc'
  have pp : ∀ z ∈ U, 0 < (P z).re := by
    intro z hz
    by_cases nz : z = 0
    · rw [nz,p0]; norm_num
    have := (st.2.2.2.2 z hz nz).2
    rwa [show J 0 f z = P z by
      unfold J
      rw [rel z hz,mul_div_cancel_left₀ _ (st.2.2.2.2 z hz nz).1]
      simp] at this
  let Q := fun z => (P z)⁻¹
  have hq : DifferentiableOn ℂ Q U := hp.inv pn
  have q0 : Q 0 = 1 := by simp [Q,p0]
  have qp : ∀ z ∈ U, 0 < (Q z).re := by
    intro z hz
    simp only [Q]
    rw [Complex.inv_re]
    exact div_pos (pp z hz) (Complex.normSq_pos.mpr (pn z hz))
  let a : ℂ := 1-β
  have eq : ∀ z ∈ U, a*E 0 Q z = 1-F z*Q z := by
    intro z hz
    have hd := ((hp.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv (pn z hz)).deriv
    have hd' : deriv Q z = -deriv P z/P z^2 := hd
    have := pn z hz
    unfold E
    rw [hd',eF z hz]
    simp only [Q,E,a]
    push_cast
    field_simp
    ring
  have fz : ∀ z ∈ U, F z*(1-y*z^2) = 1+a*y*z^2 := by
    intro z hz
    have := ew z hz
    rw [wz z hz] at this
    push_cast at this
    simp only [a]
    linear_combination this
  have hE := eH 0 hq
  let X := fun z => Q z+a*E 0 Q z
  let M := fun z => (fun _ : ℂ => (-1:ℂ)) z+1*X z
  let Y := fun z => E 0 Q z+(-1)*Q z
  let K := fun z => (fun _ : ℂ => -y) z+(y*a)*Y z
  have hX : DifferentiableOn ℂ X U := hq.add ((differentiableOn_const _).mul hE)
  have hY : DifferentiableOn ℂ Y U := hE.add ((differentiableOn_const _).mul hq)
  have hM : DifferentiableOn ℂ M U := (differentiableOn_const _).add ((differentiableOn_const _).mul hX)
  have hK : DifferentiableOn ℂ K U := (differentiableOn_const _).add ((differentiableOn_const _).mul hY)
  have MK : ∀ z ∈ U, M z = z^2*K z := by
    intro z hz
    simp only [M,K,X,Y]
    linear_combination (1-y*z^2)*(eq z hz)-Q z*(fz z hz)
  have M0 : M 0 = 0 := by rw [MK 0 origin]; ring
  have DM : Set.EqOn (D M) (fun z => z*K z) U := by
    apply extend (holo hM) (differentiableOn_id.mul hK)
    intro z hz
    rw [peel,M0,MK z hz]
    simp only [Pi.mul_apply,id]
    ring
  have DDM : Set.EqOn (D (D M)) K U := by
    apply extend (holo (holo hM)) hK
    intro z hz
    rw [peel,DM hz,DM origin]
    ring
  have coefM : ∀ n : ℕ, D^[n+1] M 0 = (1+a*(n+1))*D^[n+1] Q 0 := by
    intro n
    rw [show D^[n+1] M 0 = _ from linN (differentiableOn_const _) hX 1 (n+1) origin]
    dsimp only
    rw [constN,show D^[n+1] X 0 = _ from linN hq hE a (n+1) origin]
    dsimp only
    rw [eulerN 0 hq (n+1) origin,e0]
    push_cast
    ring
  have coefK : ∀ n : ℕ, D^[n+1] K 0 = y*a*n*D^[n+1] Q 0 := by
    intro n
    rw [show D^[n+1] K 0 = _ from linN (differentiableOn_const _) hY (y*a) (n+1) origin]
    dsimp only
    rw [constN,show D^[n+1] Y 0 = _ from linN hE hq (-1) (n+1) origin]
    dsimp only
    rw [eulerN 0 hq (n+1) origin,e0]
    push_cast
    ring
  have shift : ∀ n : ℕ, D^[n+2] M 0 = D^[n] K 0 := by
    intro n
    rw [Function.iterate_add_apply]
    exact dEqN DDM n origin
  have first2 : (1+2*a)*D^[2] Q 0 = -y*(1+a) := by
    have h1 := coefM 1
    rw [show D^[1+1] M 0 = K 0 from shift 0] at h1
    have : K 0 = -y*(1+a) := by simp only [K,Y,e0,q0]; ring
    rw [this] at h1
    push_cast at h1
    linear_combination -h1
  have next : ∀ n : ℕ, (1+a*(n+3))*D^[n+3] Q 0 = y*a*n*D^[n+1] Q 0 := by
    intro n
    rw [← coefK n,← shift (n+1),coefM (n+2)]
    push_cast
    ring
  -- moduli of the even coefficients
  let r := β-1
  have r0 : 0 < r := by unfold r; linarith
  have r2 : r < 1/2 := by unfold r; linarith
  have ar : a = -(r:ℂ) := by simp [a,r]
  let s := fun m : ℕ => ‖D^[2*m+2] Q 0‖
  have sb : ∀ m, s m ≤ 2 := fun m => carath hq q0 qp _ (by omega)
  have s0 : (1-2*r)*s 0 = 1-r := by
    have := congrArg norm first2
    rw [norm_mul,norm_mul,norm_neg,ny,one_mul,ar,
      show 1+2*(-(r:ℂ)) = ((1-2*r:ℝ):ℂ) by push_cast; ring,
      show 1+ -(r:ℂ) = ((1-r:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith),abs_of_pos (by linarith)] at this
    exact this
  have s0p : 0 < s 0 := by
    by_contra! h
    nlinarith
  have r3 : r ≤ 1/3 := by nlinarith [sb 0]
  rcases r3.lt_or_eq with r3|r3
  · apply grow r0 r3 s s0p (fun _ => norm_nonneg _) _ sb
    intro m
    have := congrArg norm (next (2*m+1))
    rw [norm_mul,norm_mul,norm_mul,norm_mul,ny,one_mul,ar,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos r0,Complex.norm_natCast,
      show 1+ -(r:ℂ)*(((2*m+1:ℕ):ℂ)+3) = ((1-2*r*(m+2):ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs] at this
    push_cast at this
    exact this
  -- the boundary case `β = 4/3`
  have av : a = -1/3 := by rw [ar,r3]; push_cast; ring
  obtain ⟨u,hu,u0,eu,_,hy',g1,g2⟩ := pairW (d := 0) one_pos hq q0 (by simpa using qp)
  have q1 : D Q 0 = 0 := by
    have h1 := coefM 0
    have : D^[0+1] M 0 = 0 := by
      change D M 0 = 0
      rw [DM origin]; simp
    rw [this,av] at h1
    have h2 : D^[0+1] Q 0 = D Q 0 := rfl
    rw [h2] at h1
    push_cast at h1
    linear_combination -(3/2)*h1
  have q2 : D (D Q) 0 = -2*y := by
    have h2 : D^[2] Q 0 = D (D Q) 0 := rfl
    rw [h2,av] at first2
    linear_combination 3*first2
  simp only [Complex.ofReal_zero,sub_zero,mul_one] at g1 g2
  have ux : D u 0 = 0 := by rw [q1] at g1; linear_combination -g1/2
  have uy : D (D u) 0 = -y := by rw [q2,ux] at g2; linear_combination -g2/2
  have uz := rigid hu u0 ux (by rw [uy,norm_neg,ny])
  rw [uy] at uz
  let R := fun z => (fun _ : ℂ => -y) z+(-y)*Q z
  have hR : DifferentiableOn ℂ R U := (differentiableOn_const _).add ((differentiableOn_const _).mul hq)
  have QR : ∀ z ∈ U, Q z-1 = z^2*R z := by
    intro z hz
    have := eu z hz
    rw [uz z hz] at this
    simp only [R]
    push_cast at this
    linear_combination this
  have DQ : Set.EqOn (D Q) (fun z => z*R z) U := by
    apply extend (holo hq) (differentiableOn_id.mul hR)
    intro z hz
    rw [peel,q0,QR z hz]
    simp only [Pi.mul_apply,id]
    ring
  have DDQ : Set.EqOn (D (D Q)) R U := by
    apply extend (holo (holo hq)) hR
    intro z hz
    rw [peel,DQ hz,DQ origin]
    ring
  have q4 : D^[4] Q 0 = 2*y^2 := by
    have h1 : D^[4] Q 0 = D^[2] R 0 := dEqN DDQ 2 origin
    rw [h1,show D^[2] R 0 = _ from linN (differentiableOn_const _) hq (-y) 2 origin]
    dsimp only
    rw [constN,show D^[2] Q 0 = D (D Q) 0 from rfl,q2]
    ring
  have h4 := next 1
  rw [show D^[1+3] Q 0 = D^[4] Q 0 from rfl,show D^[1+1] Q 0 = D (D Q) 0 from rfl,q4,q2,av] at h4
  push_cast at h4
  have : y^2 = 0 := by linear_combination -(3/4)*h4
  rw [pow_eq_zero_iff two_ne_zero] at this
  rw [this,norm_zero] at ny
  exact zero_ne_one ny

/-- **The question of Elin, Jacobzon and Tuneski on Mocanu's line.** For `β < 3/2` their bound
is the exact maximum for every `μ` precisely when `β ≤ 1`. -/
theorem filtration {β : ℝ} (hβ : β < 3/2) :
    (∀ μ : ℂ, IsGreatest (FS (1-β) (β/2) μ) (max ((2-β)/(6-4*β)) ‖1-μ‖)) ↔ β ≤ 1 := by
  refine ⟨fun h => ?_,fun h μ => ejtSharp h μ⟩
  by_contra! lo
  obtain ⟨f,p,hc,hp,e⟩ := (h 1).1
  have m0 : 0 < (2-β)/(6-4*β) := div_pos (by linarith) (by linarith)
  rw [sub_self,norm_zero,max_eq_left m0.le,one_mul,c2 hp,c3 hp] at e
  exact ejtNot lo hβ hc e.symm

/-- The function `z/(1-z)` lies in every class of Mocanu's line with `β < 2`. -/
theorem halfPlane {β : ℝ} (hβ : β < 2) :
    ∃ f : ℂ → ℂ, Class (1-β) (β/2) f ∧ D (D f) 0 = 1 ∧ D (D (D f)) 0 = 1 := by
  have n1 : ∀ z ∈ U, (1:ℂ)-z ≠ 0 := fun z hz => (den hz).1
  have hd : ∀ z ∈ U, HasDerivAt (fun z : ℂ => z/(1-z)) (1/(1-z)^2) z := by
    intro z hz
    apply ((hasDerivAt_id' z).div ((hasDerivAt_id' z).const_sub 1) (n1 z hz)).congr_deriv
    congr 1; ring
  have hd2 : ∀ z ∈ U, HasDerivAt (deriv (fun z : ℂ => z/(1-z))) (2/(1-z)^3) z := by
    intro z hz
    have h : HasDerivAt (fun z : ℂ => 1/(1-z)^2) (2/(1-z)^3) z := by
      have := n1 z hz
      apply ((hasDerivAt_const z (1:ℂ)).div (((hasDerivAt_id' z).const_sub 1).pow 2)
        (pow_ne_zero 2 this)).congr_deriv
      field_simp
      norm_num
      ring
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hd w hw).deriv
  have hh : DifferentiableOn ℂ (fun z : ℂ => z/(1-z)) U :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun z : ℂ => 1/(1-z)) U := fun z hz =>
    ((hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id' z).const_sub 1)
      (n1 z hz)).differentiableAt.differentiableWithinAt
  have e1 : Set.EqOn (D (fun z : ℂ => z/(1-z))) (fun z => 1/(1-z)) U := by
    apply extend (holo hh) hg
    intro z hz
    rw [peel]; simp [div_eq_mul_inv]
  have e2 : Set.EqOn (D (fun z : ℂ => 1/(1-z))) (fun z => 1/(1-z)) U := by
    apply extend (holo hg) hg
    intro z hz
    have := n1 z hz
    rw [peel]
    field_simp
    ring
  refine ⟨fun z => z/(1-z),⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    by simp,by rw [(hd 0 origin).deriv]; norm_num,?_,?_⟩,?_,?_⟩
  · intro z hz
    rw [(hd z hz).deriv]
    exact one_div_ne_zero (pow_ne_zero 2 (n1 z hz))
  · intro z hz nz
    have m := n1 z hz
    refine ⟨div_ne_zero nz m,?_⟩
    have e : J (1-β) (fun z => z/(1-z)) z = (((β-1):ℝ):ℂ)+((2-β:ℝ):ℂ)*(1/(1-z)) := by
      unfold J
      rw [(hd z hz).deriv,(hd2 z hz).deriv]
      push_cast
      field_simp
      ring
    have p := lPos z hz
    have h : (1:ℂ)/(1-z) = ((1/2:ℝ):ℂ)*(1+L z) := by
      unfold L; push_cast; field_simp; ring
    rw [e,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,h,Complex.re_ofReal_mul,
      Complex.add_re,Complex.one_re]
    nlinarith [mul_pos (show 0 < 2-β by linarith) p]
  · rw [dEq e1 origin,e2 origin]; norm_num
  · rw [dEq (dEq e1) origin,dEq e2 origin,e2 origin]; norm_num

/-- For `1 < β < 3/2` the bound at a given `μ` is attained exactly when `|1-μ|` is the larger term. -/
theorem ejtBeyond {β : ℝ} (lo : 1 < β) (hi : β < 3/2) (μ : ℂ) :
    IsGreatest (FS (1-β) (β/2) μ) (max ((2-β)/(6-4*β)) ‖1-μ‖) ↔ (2-β)/(6-4*β) ≤ ‖1-μ‖ := by
  have m0 : 0 < (2-β)/(6-4*β) := div_pos (by linarith) (by linarith)
  constructor
  · intro h
    by_contra! small
    obtain ⟨f,p,hc,hp,e⟩ := h.1
    obtain ⟨x,y,hx,hy,ex,er⟩ := ejtUpper hi hc μ
    rw [max_eq_left small.le,c2 hp,c3 hp,er] at e
    have t := norm_add_le ((1-μ)*x^2) ((((2-β)/(6-4*β):ℝ):ℂ)*y)
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0,← e] at t
    have hy' := mul_le_mul_of_nonneg_left hy m0.le
    have x0 : ‖x‖^2 = 0 := by
      by_contra ne
      have : 0 < ‖x‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ne)
      nlinarith [mul_lt_mul_of_pos_right small this]
    have x0' : x = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp x0)
    apply ejtNot lo hi hc
    have z : D (D f) 0 = 0 := by rw [ex,x0']
    rw [z] at er ⊢
    rw [show D (D (D f)) 0-(0:ℂ)^2 = D (D (D f)) 0-μ*0^2 by ring,er,← e]
  · intro big
    rw [max_eq_right big]
    constructor
    · obtain ⟨f,hc,e1,e2⟩ := halfPlane (β := β) (by linarith)
      have := fsMem hc μ
      rwa [e1,e2,one_pow,mul_one] at this
    rintro v ⟨f,p,hc,hp,rfl⟩
    obtain ⟨x,y,hx,hy,_,e⟩ := ejtUpper hi hc μ
    rw [c2 hp,c3 hp,e]
    have h := norm_add_le ((1-μ)*x^2) ((((2-β)/(6-4*β):ℝ):ℂ)*y)
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m0] at h
    have x2 : ‖x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sub_nonneg.mpr big),
      mul_le_mul_of_nonneg_left hy m0.le]

end
end OAMD.Mocanu
