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

/-! Mocanu's operator for functions with a gap. The first part, up to the heading "Functions with a gap",
is a toolkit taken unchanged from our study OAMD-2026-0029. -/
open scoped ComplexConjugate Topology
open Filter Metric
namespace OAMD.Gap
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

/-! Functions with a gap: `F = 1 + z^p G`, `Q = 1 + z^p W`, `f = z + z^(p+1) H`. -/

theorem solveAny {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K U) {b : ℝ} (hb : b < 1) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S U ∧ ∀ z ∈ U, z*deriv S z = (b:ℂ)*(S z-K z) := by
  obtain ⟨R,hR,_,e⟩ := solve (G := fun z => K z-(K 0-1)) (hK.sub_const _) (by ring) hb
  refine ⟨fun z => R z+(K 0-1),hR.add_const _,?_⟩
  intro z hz
  rw [deriv_add_const,e z hz]
  ring

theorem gapH {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (p : ℕ) :
    DifferentiableOn ℂ (fun z => 1+z^p*G z) U :=
  (differentiableOn_const _).add ((differentiableOn_pow p).mul hG)

theorem gap0 {p : ℕ} (p0 : p ≠ 0) (G : ℂ → ℂ) : (fun z : ℂ => 1+z^p*G z) 0 = 1 := by
  simp [p0]

/-- The linear equation has a solution with the same gap. -/
theorem equation {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) {p : ℕ} (p0 : p ≠ 0) {a : ℝ}
    (an : a ≠ 0) (hb : -1/a < p) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W U ∧
      ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z := by
  let b := -1/a
  let β := b-p
  have β0 : β < 0 := sub_neg.mpr hb
  have βc : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr β0.ne
  have hβ : (β:ℂ) = (b:ℂ)-(p:ℂ) := by simp [β]
  have ab : (a:ℂ)*(b:ℂ) = -1 := by
    rw [← Complex.ofReal_mul]; unfold b; rw [mul_div_cancel₀ _ an]; simp
  obtain ⟨B,hB,_,db⟩ := primitive (gapH hG p) (gap0 p0 G) b
  let K := fun z => -(b:ℂ)/(β:ℂ)*(G z*Complex.exp (-B z))
  have hK : DifferentiableOn ℂ K U := (differentiableOn_const _).mul (hG.mul hB.neg.cexp)
  obtain ⟨Y,hY,dY⟩ := solveAny hK (β0.trans one_pos)
  refine ⟨fun z => Complex.exp (B z)*Y z,hB.cexp.mul hY,?_⟩
  intro z hz
  have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hd := (((hB.differentiableAt n).hasDerivAt.cexp).mul
    (hY.differentiableAt n).hasDerivAt).deriv
  change (a:ℂ)*(z*deriv ((fun z => Complex.exp (B z))*Y) z) =
    -(1+z^p*G z)*(Complex.exp (B z)*Y z)-a*p*(Complex.exp (B z)*Y z)-G z
  rw [hd]
  have inv : Complex.exp (B z)*Complex.exp (-B z) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have bk : (β:ℂ)*K z = -(b:ℂ)*(G z*Complex.exp (-B z)) := by
    unfold K; field_simp
  have h1 := db z hz
  have h2 := dY z hz
  linear_combination (a:ℂ)*Complex.exp (B z)*Y z*h1+(a:ℂ)*Complex.exp (B z)*h2 -
    (a:ℂ)*Complex.exp (B z)*bk+(a:ℂ)*Complex.exp (B z)*Y z*hβ+(a:ℂ)*(b:ℂ)*G z*inv +
    (Complex.exp (B z)*Y z*(1+z^p*G z)+G z)*ab

/-- `Q = 1 + z^p W` solves the equation of the class. -/
theorem lift {G W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) {p : ℕ} (p0 : p ≠ 0) {a : ℝ}
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z) :
    ∀ z ∈ U, (a:ℂ)*(z*deriv (fun z => 1+z^p*W z) z) = 1-(1+z^p*G z)*(1+z^p*W z) := by
  intro z hz
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0
  have hd : HasDerivAt (fun z => 1+z^(m+1)*W z)
      ((((m+1:ℕ):ℂ)*z^m)*W z+z^(m+1)*deriv W z) z := by
    have h := (hasDerivAt_pow (m+1) z).fun_mul
      (hW.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [Nat.add_sub_cancel] at h
    exact h.const_add 1
  have e := eq z hz
  rw [hd.deriv]
  linear_combination z^(m+1)*e

/-- Dividing a bounded function by a power of `z`. -/
theorem strip : ∀ (n : ℕ) {w g : ℂ → ℂ}, disk w → DifferentiableOn ℂ g U →
    (∀ z ∈ U, w z = z^n*g z) → disk g
  | 0, w, g, hw, hg, e => ⟨hg,fun z hz => by
      have := hw.2 z hz
      rwa [e z hz,pow_zero,one_mul] at this⟩
  | n+1, w, g, hw, hg, e => by
    have h := strip n (g := fun z => z*g z) hw (differentiableOn_id.mul hg)
      (fun z hz => by rw [e z hz]; ring)
    have s := schwarz h (by simp)
    have q : Set.EqOn g (D (fun z => z*g z)) U :=
      extend hg s.1 (fun z _ => by rw [peel]; simp)
    exact ⟨hg,fun z hz => by rw [q hz]; exact s.2 z hz⟩

/-- The boundary Schwarz lemma for a zero of order `p`, sharp form. -/
theorem julia {w g : ℂ → ℂ} {p : ℕ} (hg : disk g) (e : ∀ z ∈ U, w z = z^p*g z) (w1 : w 1 = 1)
    {b : ℝ} (hd : HasDerivAt w (b:ℂ) 1) : (p:ℝ)+(1-‖g 0‖)/(1+‖g 0‖) ≤ b := by
  obtain ⟨h,hh,eh⟩ := step hg
  set c := ‖g 0‖ with hc
  have c0 : 0 ≤ c := norm_nonneg _
  have c1 : c ≤ 1 := hg.2 0 origin
  have ha : HasDerivAt w (b:ℂ) ((1:ℝ):ℂ) := by simpa using hd
  have he := ha.real_of_complex
  rw [Complex.ofReal_re] at he
  set κ := (1-c)/(1+c) with hκ
  have lim : Tendsto (fun s : ℝ => ∑ i ∈ Finset.range p, s^i+s^p*(κ*(1+s)/2)) (𝓝[<] 1)
      (𝓝 ((p:ℝ)+κ)) := by
    have ct : ContinuousAt (fun s : ℝ => ∑ i ∈ Finset.range p, s^i+s^p*(κ*(1+s)/2)) 1 := by
      fun_prop
    have := ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have v : ∑ i ∈ Finset.range p, (1:ℝ)^i+1^p*(κ*(1+1)/2) = (p:ℝ)+κ := by
      simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    rwa [v] at this
  apply le_of_tendsto_of_tendsto lim (hasDerivAt_iff_tendsto_slope_left_right.mp he).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs hp
  change s < 1 at hs
  change 0 < s at hp
  have es : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hp]
  have su : (s:ℂ) ∈ U := mem_ball_zero_iff.mpr (es.trans_lt hs)
  set T := ‖g s‖ with hT
  have g0 : 0 ≤ T := norm_nonneg _
  have g1 : T ≤ 1 := hg.2 s su
  have s2 : 0 ≤ 1-s^2 := by nlinarith
  have key : (1-s^2)*(1-c) ≤ 2*(1+c)*(1-T) := by
    rcases c1.eq_or_lt with c1|c1
    · rw [c1]; nlinarith
    let N := ‖1-conj (g 0)*g s‖
    have n0 : 1-c ≤ N := by
      have h1 := norm_sub_norm_le (1:ℂ) (conj (g 0)*g s)
      rw [norm_one,norm_mul,RCLike.norm_conj] at h1
      have : ‖g 0‖*‖g s‖ ≤ c := mul_le_of_le_one_right c0 g1
      change 1-c ≤ N
      linarith
    have id := diskIdentity (g 0) (g s)
    have q := peel g s
    rw [eh s su] at q
    have qn : ‖g s-g 0‖ ≤ s*N := by
      rw [← q,norm_mul,norm_mul,es]
      have := mul_le_of_le_one_left (norm_nonneg (1-conj (g 0)*g s)) (hh.2 s su)
      exact mul_le_mul_of_nonneg_left this hp.le
    have qs : ‖g s-g 0‖^2 ≤ s^2*N^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) qn 2
    have p1 : (1-s^2)*N^2 ≤ (1-c^2)*(1-T^2) := by
      have : N^2-‖g s-g 0‖^2 = (1-c^2)*(1-T^2) := id
      nlinarith
    have p2 : (1-s^2)*(1-c)^2 ≤ (1-s^2)*N^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) n0 2) s2
    have p3 : (1-c)*((1-s^2)*(1-c)) ≤ (1-c)*((1+c)*(1-T^2)) := by nlinarith
    have p4 := le_of_mul_le_mul_left p3 (by linarith)
    have p5 : (1+c)*(1-T^2) ≤ (1+c)*(2*(1-T)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-T)]) (by linarith)
    linarith
  have wb : (w s).re ≤ s^p*T := by
    apply (Complex.re_le_norm _).trans
    rw [e s su,norm_mul,norm_pow,es]
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hs)).mpr
  simp only [Complex.ofReal_one,w1,Complex.one_re]
  have kk : (1-s^2)*κ ≤ 2*(1-T) := by
    rw [hκ,← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  have m := mul_le_mul_of_nonneg_left kk (pow_nonneg hp.le p)
  have geo := geom_sum_mul s p
  have : (∑ i ∈ Finset.range p, s^i+s^p*(κ*(1+s)/2))*(s-1) =
      s^p-1-s^p*((1-s^2)*κ)/2 := by
    linear_combination geo
  rw [this]
  linarith

/-- What a zero of `Q = 1 + z^p W` would imply. -/
theorem hit {a : ℝ} (an : a ≠ 0) {p : ℕ} (p0 : p ≠ 0) {G W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W U)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re)
    {v : ℂ} (hv : v ∈ U) (bad : (1+v^p*W v).re ≤ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p:ℝ)+(1-r*(‖W 0‖/2))/(1+r*(‖W 0‖/2)) ≤ -2/a := by
  let Q := fun z => 1+z^p*W z
  have hq : DifferentiableOn ℂ Q U := gapH hW p
  have q0 : Q 0 = 1 := gap0 p0 W
  have eQ := lift hW p0 eq
  obtain ⟨z,hz,nz,h0,small⟩ := zero (Q := Q) (F := fun z => 1+z^p*G z) hq q0 eQ fp v hv bad
  obtain ⟨hw,w0⟩ := vdisk hq q0 hz small
  have dz : (a:ℂ)*(1*z*deriv Q (1*z)) = 1 := by
    rw [one_mul]
    have := eQ z hz
    change _ = 1-_*Q z at this
    rw [h0,mul_zero,sub_zero] at this
    exact this
  obtain ⟨w1,wd⟩ := vcontact an hq one_ne_zero (by rwa [one_mul]) (by rwa [one_mul]) dz
  rw [div_one] at wd
  have z1 := mem_ball_zero_iff.mp hz
  have sub : Set.MapsTo (fun x : ℂ => x*z) U U := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp hx).le).trans_lt z1
  have ne : ∀ x ∈ U, 1+Q (x*z) ≠ 0 := by
    intro x hx h
    have re := congrArg Complex.re h
    have := small (x*z) (by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le)
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at re
    linarith
  have hc : DifferentiableOn ℂ (fun x : ℂ => x*z) U := differentiableOn_id.mul_const z
  let g := fun x => -(z^p*W (x*z))/(1+Q (x*z))
  have hg : DifferentiableOn ℂ g U :=
    (((differentiableOn_const _).mul (hW.comp hc sub)).neg).div
      ((differentiableOn_const _).add (hq.comp hc sub)) ne
  have eg : ∀ x ∈ U, V Q z x = x^p*g x := by
    intro x _
    unfold V g
    rw [← mul_div_assoc]
    congr 1
    simp only [Q,mul_pow]
    ring
  have dg := strip p hw hg eg
  have j := julia dg eg w1 wd
  have n0 : ‖g 0‖ = ‖z‖^p*(‖W 0‖/2) := by
    simp only [g,zero_mul,q0]
    rw [norm_div,norm_neg,norm_mul,norm_pow]
    norm_num
    ring
  rw [n0] at j
  exact ⟨‖z‖^p,by positivity,pow_lt_one₀ (norm_nonneg _) z1 p0,j⟩

theorem start {a : ℝ} {p : ℕ} (p0 : p ≠ 0) {G W : ℂ → ℂ}
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z) :
    ‖G 0‖ = |1+a*p| * ‖W 0‖ := by
  have h := eq 0 origin
  rw [zero_mul,mul_zero,zero_pow p0,zero_mul,add_zero] at h
  have : G 0 = -(((1+a*p:ℝ):ℂ)*W 0) := by push_cast; linear_combination h
  rw [this,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]

/-- `|F_p| ≤ 2`. -/
theorem lead {p : ℕ} (p0 : p ≠ 0) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re) : ‖G 0‖ ≤ 2 := by
  have ne : ∀ z ∈ U, 1+z^p*G z+1 ≠ 0 := fun z hz => (cayley _ (fp z hz)).1
  have hw : disk (fun z => ((1+z^p*G z)-1)/((1+z^p*G z)+1)) :=
    ⟨((gapH hG p).sub_const 1).div ((gapH hG p).add_const 1) ne,
      fun z hz => (cayley _ (fp z hz)).2⟩
  have h := (strip p (g := fun z => G z/((1+z^p*G z)+1)) hw
    (hG.div ((gapH hG p).add_const 1) ne) (fun z _ => by
      rw [← mul_div_assoc]; congr 1; ring)).2 0 origin
  simp only [zero_pow p0,zero_mul,add_zero] at h
  rw [norm_div,show ‖(1:ℂ)+1‖ = 2 by norm_num] at h
  linarith

/-- No zeros when `a > 0` or `a p ≤ -2`. -/
theorem positiveA {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (ha : a*p ≤ -2 ∨ 0 < a) {G W : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hW : DifferentiableOn ℂ W U)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re) : ∀ z ∈ U, 0 < (1+z^p*W z).re := by
  intro v hv
  by_contra! bad
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  have an : a ≠ 0 := by rintro rfl; rcases ha with h|h <;> linarith
  obtain ⟨r,r0,r1,h⟩ := hit an p0 hW eq fp hv bad
  have l := lead p0 hG fp
  rw [start p0 eq] at l
  have big : 1 ≤ |1+a*p| := by
    rcases ha with h|h
    · rw [abs_of_neg (by linarith)]; linarith
    · have := mul_pos h pp
      rw [abs_of_pos (by linarith)]; linarith
  have w2 : ‖W 0‖ ≤ 2 := by nlinarith [norm_nonneg (W 0)]
  have c1 : r*(‖W 0‖/2) < 1 := by nlinarith [norm_nonneg (W 0)]
  have c0 : 0 ≤ r*(‖W 0‖/2) := by positivity
  have k : 0 < (1-r*(‖W 0‖/2))/(1+r*(‖W 0‖/2)) := div_pos (by linarith) (by linarith)
  have : -2/a ≤ p := by
    rcases ha with h|h
    · rw [div_le_iff_of_neg (by nlinarith)]; linarith
    · exact (div_neg_of_neg_of_pos (by norm_num) h).le.trans pp.le
  linarith

/-- No zeros when `-2/p < a < -2/(p+1)` and the first coefficient is small. -/
theorem positiveB {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (lo : -2 < a*p) (hi : a*(p+1) < -2)
    {G W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re)
    (sm : ‖G 0‖*(2+(p-1)*a) ≤ 2*|1+a*p| * (-(p+1)*a-2)) : ∀ z ∈ U, 0 < (1+z^p*W z).re := by
  intro v hv
  by_contra! bad
  have pp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p0
  have a0 : a < 0 := by by_contra! h; nlinarith
  obtain ⟨r,r0,r1,h⟩ := hit a0.ne p0 hW eq fp hv bad
  rw [start p0 eq] at sm
  have big : 0 < |1+a*p| := by
    apply abs_pos.mpr
    nlinarith
  set t := ‖W 0‖/2 with ht
  have t0 : 0 ≤ t := by positivity
  have tt : t*(2+(p-1)*a) ≤ -(p+1)*a-2 := by
    apply le_of_mul_le_mul_left _ (mul_pos two_pos big)
    calc 2*|1+a*p| * (t*(2+(p-1)*a)) = |1+a*p| * ‖W 0‖*(2+(p-1)*a) := by rw [ht]; ring
      _ ≤ _ := sm
  have c0 : 0 ≤ r*t := by positivity
  rw [le_div_iff_of_neg a0] at h
  have e : ((p:ℝ)+(1-r*t)/(1+r*t))*a*(1+r*t) = p*a*(1+r*t)+(1-r*t)*a := by
    field_simp
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+r*t by linarith)
  rw [e] at this
  have : r*(t*(2+(p-1)*a)) ≤ r*(-(p+1)*a-2) := mul_le_mul_of_nonneg_left tt r0
  nlinarith
/-- The function `f = z + z^(p+1) H` with `z f' / f = P`. -/
theorem build {p : ℕ} (p0 : p ≠ 0) {N P : ℂ → ℂ} (hN : DifferentiableOn ℂ N U)
    (e : ∀ z ∈ U, P z = 1+z^p*N z) (pn : ∀ z ∈ U, P z ≠ 0) :
    ∃ f H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      DifferentiableOn ℂ f U ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z ∈ U, deriv f z ≠ 0) ∧ (∀ z ∈ U, z ≠ 0 → f z ≠ 0) ∧
      ∀ z ∈ U, z*deriv f z = f z*P z := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  have pc : (p:ℂ) ≠ 0 := by exact_mod_cast p0
  obtain ⟨C,hC,dC⟩ := solveAny (hN.div_const (p:ℂ)) (b := -p) (by linarith)
  let B := fun z => z^p*C z
  have hB : DifferentiableOn ℂ B U := (differentiableOn_pow p).mul hC
  have b0 : B 0 = 0 := by simp [B,p0]
  have db : ∀ z ∈ U, z*deriv B z = P z-1 := by
    intro z hz
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0
    have hd : HasDerivAt B ((((m+1:ℕ):ℂ)*z^m)*C z+z^(m+1)*deriv C z) z := by
      have h := (hasDerivAt_pow (m+1) z).fun_mul
        (hC.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      rw [Nat.add_sub_cancel] at h
      exact h
    have q := dC z hz
    have r : ((m+1:ℕ):ℂ)*(N z/((m+1:ℕ):ℂ)) = N z := mul_div_cancel₀ _ pc
    rw [hd.deriv,e z hz]
    rw [Complex.ofReal_neg,Complex.ofReal_natCast] at q
    linear_combination z^(m+1)*q+z^(m+1)*r
  let f := fun z => z*Complex.exp (B z)
  have df : ∀ z ∈ U, deriv f z = Complex.exp (B z)*P z := by
    intro z hz
    have h := ((hasDerivAt_id' z).mul
      (hB.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv
    have d := db z hz
    exact h.trans (by linear_combination Complex.exp (B z)*d)
  have hD : Differentiable ℂ (dslope Complex.exp 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn
  refine ⟨f,fun z => C z*dslope Complex.exp 0 (B z),hC.mul (hD.comp_differentiableOn hB),?_,
    differentiableOn_id.mul hB.cexp,by simp [f],by rw [df 0 origin,b0,e 0 origin]; simp [p0],
    fun z hz => (df z hz).symm ▸ mul_ne_zero (Complex.exp_ne_zero _) (pn z hz),
    fun z _ hn => mul_ne_zero hn (Complex.exp_ne_zero _),?_⟩
  · intro z _
    have h := peel Complex.exp (B z)
    rw [Complex.exp_zero] at h
    unfold D at h
    change z*Complex.exp (B z) = z+z^(p+1)*(C z*dslope Complex.exp 0 (B z))
    simp only [B] at h ⊢
    linear_combination -z*h
  intro z hz
  rw [df z hz,← mul_assoc]

theorem make {a : ℝ} {p : ℕ} (p0 : p ≠ 0) {N P G : ℂ → ℂ} (hN : DifferentiableOn ℂ N U)
    (hP : DifferentiableOn ℂ P U) (e : ∀ z ∈ U, P z = 1+z^p*N z) (pn : ∀ z ∈ U, P z ≠ 0)
    (eJ : ∀ z ∈ U, z ≠ 0 → P z+(a:ℂ)*(z*deriv P z/P z) = 1+z^p*G z)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re) :
    ∃ f H : ℂ → ℂ, Class a 0 f ∧ DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  obtain ⟨f,H,hH,eH,hf,f0,f1,dn,fn,rel⟩ := build p0 hN e pn
  have m : ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := fun z hz nz =>
    (rewriteJ hf hP rel hz nz (dn z hz) (fn z hz nz)).trans (eJ z hz nz)
  exact ⟨f,H,⟨hf,f0,f1,dn,fun z hz nz => ⟨fn z hz nz,by rw [m z hz nz]; exact fp z hz⟩⟩,hH,eH,m⟩

/-- From a zero-free solution to a function of the class. -/
theorem ofW {a : ℝ} {p : ℕ} (p0 : p ≠ 0) {G W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U)
    (eq : ∀ z ∈ U, (a:ℂ)*(z*deriv W z) = -(1+z^p*G z)*W z-a*p*W z-G z)
    (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re) (qp : ∀ z ∈ U, 0 < (1+z^p*W z).re) :
    ∃ f H : ℂ → ℂ, Class a 0 f ∧ DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  have qn : ∀ z ∈ U, 1+z^p*W z ≠ 0 := fun z hz h => by
    have := qp z hz
    rw [h] at this
    exact lt_irrefl _ this
  have hq := gapH hW p
  apply make p0 (N := fun z => -W z/(1+z^p*W z)) (P := fun z => (1+z^p*W z)⁻¹)
    (hW.neg.div hq qn) (hq.inv qn) _ (fun z hz => inv_ne_zero (qn z hz)) _ fp
  · intro z hz
    have := qn z hz
    field_simp
    ring
  intro z hz _
  have h := qn z hz
  have he := ((hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv h).deriv
  have pq : deriv (fun z => (1+z^p*W z)⁻¹) z = -deriv (fun z => 1+z^p*W z) z/(1+z^p*W z)^2 := he
  rw [pq]
  have := lift hW p0 eq z hz
  generalize deriv (fun z => 1+z^p*W z) z = d at this ⊢
  generalize 1+z^p*W z = q at this h ⊢
  generalize 1+z^p*G z = g at this ⊢
  field_simp
  linear_combination -this

/-- Theorem A, existence. -/
theorem existsA {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (ha : a*p ≤ -2 ∨ 0 ≤ a) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re) :
    ∃ f H : ℂ → ℂ, Class a 0 f ∧ DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  rcases eq_or_ne a 0 with rfl|an
  · refine make p0 hG (gapH hG p) (fun _ _ => rfl) (fun z hz h => ?_) (by simp) fp
    have := fp z hz
    rw [h] at this
    exact lt_irrefl _ this
  have ha' : a*p ≤ -2 ∨ 0 < a := ha.imp_right (fun h => lt_of_le_of_ne h an.symm)
  have hb : -1/a < p := by
    rcases ha' with h|h
    · rw [div_lt_iff_of_neg (by nlinarith)]; linarith
    · exact (div_neg_of_neg_of_pos (by norm_num) h).trans pp
  obtain ⟨W,hW,eq⟩ := equation hG p0 an hb
  exact ofW p0 hW eq fp (positiveA p0 ha' hG hW eq fp)

/-- Theorem B (b), existence. -/
theorem existsB {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (lo : -2 < a*p) (hi : a*(p+1) < -2) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re)
    (sm : ‖G 0‖*(2+(p-1)*a) ≤ 2*|1+a*p| * (-(p+1)*a-2)) :
    ∃ f H : ℂ → ℂ, Class a 0 f ∧ DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p0
  have a0 : a < 0 := by by_contra! h; nlinarith
  have hb : -1/a < p := by
    rw [div_lt_iff_of_neg a0]; nlinarith
  obtain ⟨W,hW,eq⟩ := equation hG p0 a0.ne hb
  exact ofW p0 hW eq fp (positiveB p0 lo hi hW eq fp sm)

theorem powN : ∀ (n : ℕ) {H : ℂ → ℂ}, DifferentiableOn ℂ H U →
    Set.EqOn (D^[n] (fun z => z^n*H z)) H U
  | 0, H, _ => fun z _ => by simp
  | n+1, H, hH => by
    have h1 : DifferentiableOn ℂ (fun z => z^(n+1)*H z) U := (differentiableOn_pow _).mul hH
    have h2 : DifferentiableOn ℂ (fun z => z^n*H z) U := (differentiableOn_pow _).mul hH
    have e : Set.EqOn (D (fun z => z^(n+1)*H z)) (fun z => z^n*H z) U := by
      apply extend (holo h1) h2
      intro z _
      rw [peel]
      simp only [zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero]
      ring
    rw [Function.iterate_succ_apply]
    exact (dEqN e n).trans (powN n hH)

/-- Theorem B (a): the bound for `F_p`. -/
theorem outer {a : ℝ} {p : ℕ} (p0 : p ≠ 0) {G f : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hc : Class a 0 f) (hj : ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z) : ‖G 0‖ ≤ 2*|1+a*p| := by
  obtain ⟨P,F,hp,hF,P0,F0,pn,eP,eF,_,eJ⟩ := data one_pos hc
  have e1 : Set.EqOn F (fun z => 1+z^p*G z) U := by
    intro z hz
    by_cases h : z = 0
    · rw [h,F0]; simp [p0]
    · rw [eJ z hz h,hj z hz h]
  have pos : ∀ z ∈ U, 0 < (P z).re := by
    intro z hz
    by_cases h : z = 0
    · rw [h,P0]; simp
    have s := ((inclusion hc).2.2.2.2 z hz h).2
    have fz := ((inclusion hc).2.2.2.2 z hz h).1
    have : J 0 f z = P z := by
      unfold J
      rw [eP z hz,mul_div_cancel_left₀ _ fz]
      simp
    rwa [this] at s
  let Q := fun z => (P z)⁻¹
  have hq : DifferentiableOn ℂ Q U := hp.inv pn
  have q0 : Q 0 = 1 := by simp [Q,P0]
  have qp : ∀ z ∈ U, 0 < (Q z).re := by
    intro z hz
    simp only [Q,Complex.inv_re]
    exact div_pos (pos z hz) (Complex.normSq_pos.mpr (pn z hz))
  have hR : DifferentiableOn ℂ (fun z => G z*Q z) U := hG.mul hq
  have rel : Set.EqOn (fun z => Q z+(a:ℂ)*E 0 Q z) (fun z => 1+(-1:ℂ)*(z^p*(G z*Q z))) U := by
    intro z hz
    have he : deriv Q z = -deriv P z/P z^2 :=
      ((hp.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv (pn z hz)).deriv
    have h := eF z hz
    rw [e1 hz] at h
    have n := pn z hz
    simp only [E,zero_mul,zero_add] at h ⊢
    rw [he]
    simp only [Q]
    have h' : P z*(1+z^p*G z) = P z^2+(a:ℂ)*(z*deriv P z) := by
      rw [h]; field_simp
    field_simp
    linear_combination h'
  have l := dEqN rel p origin
  rw [linN hq (eH 0 hq) (a:ℂ) p origin] at l
  dsimp only at l
  have hpR : DifferentiableOn ℂ (fun z => z^p*(G z*Q z)) U := (differentiableOn_pow p).mul hR
  have l2 := linN (f := fun _ => (1:ℂ)) (differentiableOn_const _) hpR (-1) p origin
  rw [eulerN 0 hq p origin,l2] at l
  dsimp only at l
  rw [powN p hR origin,e0] at l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0
  rw [constN] at l
  dsimp only at l
  rw [q0] at l
  have g : G 0 = -(((1+a*((m+1:ℕ):ℝ):ℝ):ℂ)*D^[m+1] Q 0) := by
    push_cast at l ⊢
    linear_combination l
  have b := carath hq q0 qp (m+1) (by omega)
  rw [g,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [abs_nonneg (1+a*((m+1:ℕ):ℝ))]
/-- `J` of a function with a gap has the same gap. -/
theorem back {a : ℝ} {p : ℕ} (p0 : p ≠ 0) {f H : ℂ → ℂ} (hc : Class a 0 f)
    (hH : DifferentiableOn ℂ H U) (eH : ∀ z ∈ U, f z = z+z^(p+1)*H z) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  obtain ⟨P,F,hp,hF,P0,F0,pn,eP,eF,_,eJ⟩ := data one_pos hc
  have hu := gapH hH p
  have un : ∀ z ∈ U, 1+z^p*H z ≠ 0 := by
    intro z hz h
    by_cases h0 : z = 0
    · rw [h0] at h; simp [p0] at h
    apply (hc.2.2.2.2 z hz h0).1
    rw [eH z hz]
    linear_combination z*h
  have df : ∀ z ∈ U, deriv f z = 1+((p:ℂ)+1)*z^p*H z+z^(p+1)*deriv H z := by
    intro z hz
    have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have h1 : HasDerivAt (fun z => z+z^(p+1)*H z)
        (1+((((p+1:ℕ):ℂ)*z^p)*H z+z^(p+1)*deriv H z)) z := by
      have h := (hasDerivAt_pow (p+1) z).fun_mul (hH.differentiableAt n).hasDerivAt
      rw [Nat.add_sub_cancel] at h
      exact (hasDerivAt_id' z).add h
    have ev : f =ᶠ[𝓝 z] fun z => z+z^(p+1)*H z := by
      filter_upwards [n] with t ht using eH t ht
    rw [ev.deriv_eq,h1.deriv]
    push_cast; ring
  let N := fun z => ((p:ℂ)*H z+z*deriv H z)/(1+z^p*H z)
  have hN : DifferentiableOn ℂ N U :=
    (((differentiableOn_const _).mul hH).add
      (differentiableOn_id.mul (hH.deriv isOpen_ball))).div hu un
  have ePN : Set.EqOn P (fun z => 1+z^p*N z) U := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0,P0]; simp [p0]
    have h := eP z hz
    rw [df z hz,eH z hz] at h
    have h' : 1+((p:ℂ)+1)*z^p*H z+z^(p+1)*deriv H z = (1+z^p*H z)*P z := by
      apply mul_left_cancel₀ h0
      linear_combination h
    have u := un z hz
    simp only [N]
    field_simp
    linear_combination -h'
  have dP : ∀ z ∈ U, z*deriv P z = z^p*((p:ℂ)*N z+z*deriv N z) := by
    intro z hz
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0
    have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hd : HasDerivAt (fun z => 1+z^(m+1)*N z)
        ((((m+1:ℕ):ℂ)*z^m)*N z+z^(m+1)*deriv N z) z := by
      have h := (hasDerivAt_pow (m+1) z).fun_mul (hN.differentiableAt n).hasDerivAt
      rw [Nat.add_sub_cancel] at h
      exact h.const_add 1
    have ev : P =ᶠ[𝓝 z] fun z => 1+z^(m+1)*N z := by
      filter_upwards [n] with t ht using ePN ht
    rw [ev.deriv_eq,hd.deriv]
    ring
  refine ⟨fun z => N z+(a:ℂ)*(((p:ℂ)*N z+z*deriv N z)/P z),
    hN.add ((differentiableOn_const _).mul ((((differentiableOn_const _).mul hN).add
      (differentiableOn_id.mul (hN.deriv isOpen_ball))).div hp pn)),?_⟩
  intro z hz nz
  rw [← eJ z hz nz,eF z hz]
  simp only [E,zero_mul,zero_add]
  rw [dP z hz]
  have h := ePN hz
  dsimp only at h
  rw [mul_div_assoc]
  linear_combination h

theorem constDiv {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (c : ℂ)
    (hn : ∀ z ∈ U, g z ≠ 0) : DifferentiableOn ℂ (fun z => c/g z) U :=
  (differentiableOn_const c).fun_div hg hn

theorem powU {p : ℕ} (p0 : p ≠ 0) {z : ℂ} (hz : z ∈ U) : z^p ∈ U := by
  apply mem_ball_zero_iff.mpr
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) p0

theorem negU {z : ℂ} (hz : z ∈ U) : -z ∈ U :=
  mem_ball_zero_iff.mpr (by rw [norm_neg]; exact mem_ball_zero_iff.mp hz)

/-- The functions `f = z (1-z^p)^(-2/p)`, given here by `z f'/f = (1+z^p)/(1-z^p)`. -/
theorem kazantsev {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (lo : -2 ≤ a*p) (hi : a ≤ 0) :
    ∃ G f H : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ z ∈ U, 0 < (1+z^p*G z).re) ∧ Class a 0 f ∧
      DifferentiableOn ℂ H U ∧ (∀ z ∈ U, f z = z+z^(p+1)*H z) ∧
      (∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z) ∧ G 0 = 2*((1+a*p:ℝ):ℂ) := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  have n1 : ∀ z ∈ U, 1-z^p ≠ 0 := fun z hz => (den (powU p0 hz)).1
  have n2 : ∀ z ∈ U, 1+z^p ≠ 0 := fun z hz => (den (powU p0 hz)).2
  have h1 : DifferentiableOn ℂ (fun z : ℂ => 1-z^p) U :=
    (differentiableOn_const _).sub (differentiableOn_pow p)
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1+z^p) U :=
    (differentiableOn_const _).add (differentiableOn_pow p)
  let G := fun z : ℂ => (2+(a:ℂ)*p)/(1-z^p)+(a:ℂ)*p/(1+z^p)
  let N := fun z : ℂ => 2/(1-z^p)
  let P := fun z : ℂ => L (z^p)
  have hG : DifferentiableOn ℂ G U :=
    (constDiv h1 _ n1).fun_add (constDiv h2 _ n2)
  have hN : DifferentiableOn ℂ N U := constDiv h1 _ n1
  have hP : DifferentiableOn ℂ P U := lH.comp (differentiableOn_pow p) (fun _ hz => powU p0 hz)
  have e : ∀ z ∈ U, P z = 1+z^p*N z := by
    intro z hz
    have := n1 z hz
    simp only [P,N,L]
    field_simp
    ring
  have pn : ∀ z ∈ U, P z ≠ 0 := by
    intro z hz h
    have := lPos _ (powU p0 hz)
    change L (z^p) = 0 at h
    rw [h] at this
    exact lt_irrefl _ this
  have fp : ∀ z ∈ U, 0 < (1+z^p*G z).re := by
    intro z hz
    have q1 := lPos _ (powU p0 hz)
    have q2 := lPos _ (negU (powU p0 hz))
    have i : 1+z^p*G z = (((1+a*p/2:ℝ)):ℂ)*L (z^p)+((-(a*p)/2:ℝ):ℂ)*L (-z^p) := by
      have m1 := n1 z hz
      have m2 := n2 z hz
      simp only [G,L]
      rw [show 1- -z^p = 1+z^p by ring,show 1+ -z^p = 1-z^p by ring]
      push_cast
      field_simp
      ring
    rw [i,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have ap : a*p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi pp.le
    rcases lo.eq_or_lt with h|h
    · rw [← h]; norm_num; exact q2
    have := mul_pos (show 0 < 1+a*p/2 by linarith) q1
    have := mul_nonneg (show 0 ≤ -(a*p)/2 by linarith) q2.le
    linarith
  have eJ : ∀ z ∈ U, z ≠ 0 → P z+(a:ℂ)*(z*deriv P z/P z) = 1+z^p*G z := by
    intro z hz _
    have m1 := n1 z hz
    have m2 := n2 z hz
    have d : z*deriv P z = p*z^p*(2/(1-z^p)^2) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0
      have h := ((lDer (powU p0 hz)).comp z (hasDerivAt_pow (m+1) z)).deriv
      rw [Nat.add_sub_cancel] at h
      change deriv P z = _ at h
      rw [h]
      ring
    rw [d]
    simp only [P,G,L]
    field_simp
    ring
  obtain ⟨f,H,hc,hH,eH,hj⟩ := make p0 hN hP e pn eJ fp
  refine ⟨G,f,H,hG,fp,hc,hH,eH,hj,?_⟩
  simp only [G,zero_pow p0]
  push_cast
  ring

/-- The right-hand side `(1+z^p)/(1-z^p)` is not reached for `-2/p < a < 0`. -/
theorem missed {a : ℝ} {p : ℕ} (p0 : p ≠ 0) (lo : -2 < a*p) (hi : a < 0) :
    DifferentiableOn ℂ (fun z : ℂ => 2/(1-z^p)) U ∧
    (∀ z ∈ U, 0 < (1+z^p*(2/(1-z^p))).re) ∧
    ¬ ∃ f : ℂ → ℂ, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*(2/(1-z^p)) := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  have n1 : ∀ z ∈ U, 1-z^p ≠ 0 := fun z hz => (den (powU p0 hz)).1
  have h1 : DifferentiableOn ℂ (fun z : ℂ => 1-z^p) U :=
    (differentiableOn_const _).sub (differentiableOn_pow p)
  have hG : DifferentiableOn ℂ (fun z : ℂ => 2/(1-z^p)) U := constDiv h1 _ n1
  refine ⟨hG,?_,?_⟩
  · intro z hz
    have m := n1 z hz
    rw [show 1+z^p*(2/(1-z^p)) = L (z^p) by unfold L; field_simp; ring]
    exact lPos _ (powU p0 hz)
  rintro ⟨f,hc,hj⟩
  have h := outer p0 hG hc hj
  have ap : a*p < 0 := mul_neg_of_neg_of_pos hi pp
  have : |1+a*p| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  simp only [zero_pow p0,sub_zero,div_one,Complex.norm_ofNat] at h
  linarith

/-! The theorems. -/

/-- `F` belongs to the class `C_p`. -/
def InC (p : ℕ) (F : ℂ → ℂ) : Prop :=
  (∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, F z = 1+z^p*G z) ∧ ∀ z ∈ U, 0 < (F z).re

/-- `f` belongs to the class `M_a^p`. -/
def InM (a : ℝ) (p : ℕ) (f : ℂ → ℂ) : Prop :=
  Class a 0 f ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ ∀ z ∈ U, f z = z+z^(p+1)*H z

theorem split {a : ℝ} {p : ℕ} (p0 : p ≠ 0) : (a ≤ -2/p ∨ 0 ≤ a) ↔ (a*p ≤ -2 ∨ 0 ≤ a) := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  rw [le_div_iff₀ pp]

/-- Theorem A, (i) iff (iii). -/
theorem gapImage {p : ℕ} (p0 : p ≠ 0) (a : ℝ) :
    (∀ F, InC p F → ∃ f, InM a p f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = F z) ↔ a ≤ -2/p ∨ 0 ≤ a := by
  rw [split p0]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨h1,h2,h3⟩ := missed p0 hn.1 hn.2
    obtain ⟨f,hf,hj⟩ := h _ ⟨⟨_,h1,fun _ _ => rfl⟩,h2⟩
    exact h3 ⟨f,hf.1,hj⟩
  rintro ha F ⟨⟨G,hG,eF⟩,fp⟩
  obtain ⟨f,H,hc,hH,eH,hj⟩ := existsA p0 ha hG (fun z hz => by rw [← eF z hz]; exact fp z hz)
  exact ⟨f,⟨hc,H,hH,eH⟩,fun z hz nz => by rw [hj z hz nz,eF z hz]⟩

/-- Theorem A, (i) iff (ii). -/
theorem gapInside {p : ℕ} (p0 : p ≠ 0) (a : ℝ) :
    (∀ F, InC p F → ∃ f, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = F z) ↔ a ≤ -2/p ∨ 0 ≤ a := by
  constructor
  · rw [split p0]
    intro h
    by_contra! hn
    obtain ⟨h1,h2,h3⟩ := missed p0 hn.1 hn.2
    exact h3 (h _ ⟨⟨_,h1,fun _ _ => rfl⟩,h2⟩)
  intro ha F hF
  obtain ⟨f,hf,hj⟩ := (gapImage p0 a).mpr ha F hF
  exact ⟨f,hf.1,hj⟩

/-- The easy inclusion in Theorem A (iii), for every real `a`. -/
theorem gapEasy {p : ℕ} (p0 : p ≠ 0) {a : ℝ} {f : ℂ → ℂ} (hf : InM a p f) :
    ∃ F, InC p F ∧ ∀ z ∈ U, z ≠ 0 → J a f z = F z := by
  obtain ⟨hc,H,hH,eH⟩ := hf
  obtain ⟨G,hG,hj⟩ := back p0 hc hH eH
  refine ⟨fun z => 1+z^p*G z,⟨⟨G,hG,fun _ _ => rfl⟩,?_⟩,hj⟩
  intro z hz
  by_cases h : z = 0
  · rw [h]; simp [p0]
  have := (hc.2.2.2.2 z hz h).2
  rwa [hj z hz h] at this

/-- Theorem B (a): the exact maximum of `|F_p|` over the image, `F_p = G 0`. -/
theorem maxLead {p : ℕ} (p0 : p ≠ 0) {a : ℝ} (lo : -2/p ≤ a) (hi : a ≤ 0) :
    IsGreatest {v : ℝ | ∃ G f : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      (∀ z ∈ U, 0 < (1+z^p*G z).re) ∧ Class a 0 f ∧
      (∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z) ∧ v = ‖G 0‖} (2*|1+p*a|) := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  rw [mul_comm (p:ℝ) a]
  constructor
  · obtain ⟨G,f,H,hG,fp,hc,_,_,hj,h0⟩ := kazantsev p0 ((div_le_iff₀ pp).mp lo) hi
    refine ⟨G,f,hG,fp,hc,hj,?_⟩
    rw [h0,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  rintro v ⟨G,f,hG,_,hc,hj,rfl⟩
  exact outer p0 hG hc hj

/-- Theorem B (b). -/
theorem small {p : ℕ} (p0 : p ≠ 0) {a : ℝ} (lo : -2/p < a) (hi : a < -2/(p+1)) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (fp : ∀ z ∈ U, 0 < (1+z^p*G z).re)
    (sm : ‖G 0‖ ≤ 2*|1+p*a| * (((p+1)*|a|-2)/(2-(p-1)*|a|))) :
    ∃ f, InM a p f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero p0
  have l := (div_lt_iff₀ pp).mp lo
  have h := (lt_div_iff₀ (show (0:ℝ) < p+1 by linarith)).mp hi
  have a0 : a < 0 := by by_contra! c; nlinarith
  rw [abs_of_neg a0,mul_comm (p:ℝ) a,← mul_div_assoc,le_div_iff₀ (by nlinarith)] at sm
  obtain ⟨f,H,hc,hH,eH,hj⟩ := existsB p0 l h hG fp (by
    calc _ = ‖G 0‖*(2-(p-1)*-a) := by ring
      _ ≤ _ := sm
      _ = _ := by ring)
  exact ⟨f,⟨hc,H,hH,eH⟩,hj⟩

/-- Theorem B (c). -/
theorem noBall {p : ℕ} {a : ℝ} (lo : -2/(p+1) < a) (hi : a < 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ z ∈ U, 0 < (1+z^p*G z).re) ∧ G 0 = 0 ∧
      ¬ ∃ f, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = 1+z^p*G z := by
  have l := (div_lt_iff₀ (show (0:ℝ) < p+1 by positivity)).mp lo
  obtain ⟨h1,h2,h3⟩ := missed (p := p+1) (Nat.succ_ne_zero p) (a := a) (by push_cast; exact l) hi
  have e : ∀ z : ℂ, 1+z^p*(z*(2/(1-z^(p+1)))) = 1+z^(p+1)*(2/(1-z^(p+1))) := fun z => by ring
  refine ⟨fun z => z*(2/(1-z^(p+1))),differentiableOn_id.mul h1,?_,by simp,?_⟩
  · intro z hz
    rw [e]
    exact h2 z hz
  rintro ⟨f,hc,hj⟩
  exact h3 ⟨f,hc,fun z hz nz => by rw [hj z hz nz,e]⟩

/-- The function `(1+z^q)/(1-z^q)` has positive real part and is not reached for `-2/q < a < 0`.
With `q = p` this is used for Theorem A, with `q = p+1` it is the function in Theorem B (c). -/
theorem notReached {q : ℕ} (q0 : q ≠ 0) {a : ℝ} (lo : -2/q < a) (hi : a < 0) :
    (∀ z ∈ U, 0 < ((1+z^q)/(1-z^q)).re) ∧
    ¬ ∃ f, Class a 0 f ∧ ∀ z ∈ U, z ≠ 0 → J a f z = (1+z^q)/(1-z^q) := by
  have qq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero q0
  obtain ⟨_,h2,h3⟩ := missed q0 ((div_lt_iff₀ qq).mp lo) hi
  have e : ∀ z ∈ U, 1+z^q*(2/(1-z^q)) = (1+z^q)/(1-z^q) := by
    intro z hz
    have := (den (powU q0 hz)).1
    field_simp
    ring
  refine ⟨fun z hz => by rw [← e z hz]; exact h2 z hz,?_⟩
  rintro ⟨f,hc,hj⟩
  exact h3 ⟨f,hc,fun z hz nz => by rw [hj z hz nz,e z hz]⟩

end
end OAMD.Gap
