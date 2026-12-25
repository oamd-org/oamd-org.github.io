import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first free coefficient of alpha-convex functions

For `a ≤ 0` and `n ≥ 1` let `f = z + c z^(n+1) + ...` satisfy the alpha-convexity
condition with parameter `a` on the unit disk. The possible values of `c` fill exactly the
closed disk of radius `2/(n max(1, |1 + n a|))` (`coefficientDisk`), and each boundary value
belongs to exactly one function (`unique`). `hypothesis` is the case `n = 2`, `a < -1`.

The sections "Analytic tools" and "A linear differential equation" are taken, apart from
the namespace, from the Lean file of the study OAMD-2026-0002.
-/

open scoped ComplexConjugate Topology
open Filter Metric
namespace OAMD.Gap
noncomputable section

/-! ### Analytic tools -/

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

theorem dEq {f g : ℂ → ℂ} (e : Set.EqOn f g U) :
    Set.EqOn (D f) (D g) U := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    simp only [D,dslope_same]
    exact (show f =ᶠ[𝓝 (0:ℂ)] g from e.eventuallyEq_of_mem near).deriv_eq
  apply mul_left_cancel₀ hz0
  rw [peel,peel,e hz,e origin]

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

def Class (a : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
  (∀ z ∈ U, deriv f z ≠ 0) ∧ (∀ z ∈ U, z ≠ 0 → f z ≠ 0 ∧ 0 < (J a f z).re)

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

theorem inclusion {a : ℝ} {f : ℂ → ℂ} (hc : Class a f) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P U ∧ P 0 = 1 ∧
      (∀ z ∈ U, 0 < (P z).re) ∧ ∀ z ∈ U, z*deriv f z = f z*P z := by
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
  have e : ∀ z ∈ U, z*deriv f z = f z*P z := by
    intro z hz
    have e1 := peel f z
    rw [f0,sub_zero] at e1
    unfold P
    rw [← e1,mul_assoc,mul_div_cancel₀ _ (nd z hz)]
  refine ⟨P,hp,p0,?_,e⟩
  intro w hw
  by_contra! bad
  have cont : ContinuousOn (fun z => (P z).re) U :=
    Complex.continuous_re.comp_continuousOn hp.continuousOn
  obtain ⟨z,hz,nz,h0,hm⟩ := first cont (by simp [p0]) w hw bad
  have im := contact P z (hp.differentiableAt (isOpen_ball.mem_nhds hz)) h0 hm
  obtain ⟨fn,pos⟩ := valid z hz nz
  rw [rewriteJ hf hp e hz nz (dn z hz) fn,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im,h0,Complex.div_re (z * deriv P z) (P z),h0,im] at pos
  simp at pos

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

/-! ### A linear differential equation -/

def k (b : ℝ) (n : ℕ) := b/((n:ℝ)+1-b)
def g (b : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  -(k b n:ℂ)*a n*z^(n+1)
def dg (b : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  -(k b n:ℂ)*a n*((n:ℂ)+1)*z^n

theorem factors {b : ℝ} (hb : 0 < b) (hu : b < 1/2) (n : ℕ) :
    0 ≤ k b n ∧ k b n*((n:ℝ)+1) ≤ 1 ∧ k b n ≤ 1 := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 < (n:ℝ)+1-b := by linarith
  unfold k
  refine ⟨by positivity, ?_, (div_le_one hp).mpr (by linarith)⟩
  rw [div_mul_eq_mul_div,div_le_one hp]
  nlinarith

theorem series {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ a : ℕ → ℂ, ∀ z ∈ U, HasSum (fun n => a n*z^n) (f z) := by
  refine ⟨fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0, ?_⟩
  intro z hz
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  simpa only [sub_zero,smul_eq_mul,mul_right_comm,mul_assoc,mul_comm,mul_left_comm] using h

theorem term {b : ℝ} (hb : 0 < b) (hu : b < 1/2) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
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

theorem bound {b R : ℝ} (hb : 0 < b) (hu : b < 1/2) (a : ℕ → ℂ) (n : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ R) : ‖dg b a n z‖ ≤ ‖a n‖*R^n := by
  obtain ⟨kp,ku,_⟩ := factors hb hu n
  have nr := (norm_nonneg z).trans hz
  unfold dg
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg kp,norm_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_right ku (norm_nonneg (a n))])
    (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity) (norm_nonneg _)

theorem solve {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G U) (hg0 : G 0 = 1)
    {b : ℝ} (hb : 0 < b) (hu : b < 1/2) :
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
    have sm : Summable (fun n => ‖a n‖*R^n) := by
      simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
        using (h R hr').summable.norm
    refine ⟨?_,Summable.of_norm_bounded sm (fun n => bound hb hu a n z hr.le)⟩
    apply hasDerivAt_tsum_of_isPreconnected (g := g b a) (g' := dg b a)
      sm (isOpen_ball (x := (0:ℂ)) (ε := R)) (convex_ball _ _).isPreconnected
      (fun n y _ => (term hb hu a n y).1)
      (fun n y hy => bound hb hu a n y (mem_ball_zero_iff.mp hy).le)
      (mem_ball_self rp) _ (mem_ball_zero_iff.mpr hr)
    simp [g]
  refine ⟨fun z => 1+S z,fun z hz =>
    ((ds z hz).1.const_add 1).differentiableAt.differentiableWithinAt, by simp [init], ?_⟩
  intro z hz
  rw [((ds z hz).1.const_add 1).deriv]
  have gs : Summable (fun n => g b a n z) := by
    apply Summable.of_norm_bounded (((h z hz).summable.norm).mul_right ‖z‖)
    intro n
    obtain ⟨kp,_,kl⟩ := factors hb hu n
    simp only [g,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg kp,
      norm_pow,pow_succ]
    rw [← mul_assoc]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) kl
  have zsum := (h z hz).mul_left z
  have rel := ((show HasSum (fun n => g b a n z) (S z) from gs.hasSum).sub zsum).mul_left (b:ℂ)
  have sub := peel G z
  rw [hg0] at sub
  rw [show 1+S z-G z = S z-z*D G z by rw [sub]; ring]
  apply HasSum.unique _ rel
  exact (show HasSum (fun n => z*dg b a n z) (z*V z) from
    (ds z hz).2.hasSum.mul_left z).congr_fun (fun n => (term hb hu a n z).2.symm)

theorem primitive {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (f0 : F 0 = 1) (b : ℝ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧ B 0 = 0 ∧
      ∀ z ∈ U, z*deriv B z = (b:ℂ)*(F z-1) := by
  have h : DifferentiableOn ℂ (fun z => (b:ℂ)*D F z) (ball 0 1) :=
    (differentiableOn_const _).mul (holo hf)
  obtain ⟨B,b0,d⟩ := h.isExactOn_ball.with_val_at 0 0
  refine ⟨B,fun z hz => (d z hz).differentiableAt.differentiableWithinAt,b0,?_⟩
  intro z hz
  rw [(d z hz).deriv,mul_left_comm,peel,f0]

theorem equation {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (f0 : F 0 = 1)
    {b : ℝ} (hb : 0 < b) (hu : b < 1/2) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q U ∧ Q 0 = 1 ∧
      ∀ z ∈ U, z*deriv Q z = (b:ℂ)*(F z*Q z-1) := by
  obtain ⟨B,hB,b0,db⟩ := primitive hf f0 b
  have hG : DifferentiableOn ℂ (fun z => Complex.exp (-B z)) U := hB.neg.cexp
  obtain ⟨R,hR,r0,dr⟩ := solve hG (by simp [b0]) hb hu
  refine ⟨fun z => Complex.exp (B z)*R z, hB.cexp.mul hR, by simp [b0,r0], ?_⟩
  intro z hz
  have n : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hd := (((hB.differentiableAt n).hasDerivAt.cexp).mul
    (hR.differentiableAt n).hasDerivAt).deriv
  change z*deriv ((fun z => Complex.exp (B z))*R) z = (b:ℂ)*(F z*(Complex.exp (B z)*R z)-1)
  rw [hd]
  have inv : Complex.exp (B z)*Complex.exp (-B z) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  linear_combination Complex.exp (B z)*R z*(db z hz) + Complex.exp (B z)*(dr z hz) -
    (b:ℂ)*inv

theorem radial (w : ℂ → ℂ) (hw : disk w) (w0 : w 0 = 0) (w1 : w 1 = 1)
    (b : ℝ) (hd : HasDerivAt w (b:ℂ) 1) : 1 ≤ b := by
  have ha : HasDerivAt w (b:ℂ) ((1:ℝ):ℂ) := by simpa using hd
  have he := ha.real_of_complex
  rw [Complex.ofReal_re] at he
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp he).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs hp
  change s < 1 at hs
  change 0 < s at hp
  have es : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hp]
  have hi := (schwarz hw w0).2 s (mem_ball_zero_iff.mpr (es.trans_lt hs))
  have bound : (w s).re ≤ s := by
    apply (Complex.re_le_norm _).trans
    have h := peel w s
    rw [w0,sub_zero] at h
    rw [← h,norm_mul,es]
    exact mul_le_of_le_one_right hp.le hi
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hs)).mpr
  simp only [Complex.ofReal_one,w1,Complex.one_re,one_mul]
  linarith

theorem positive {Q F : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hu : b < 1/2)
    (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (eq : ∀ z ∈ U, z*deriv Q z = (b:ℂ)*(F z*Q z-1))
    (fp : ∀ z ∈ U, 0 < (F z).re) : ∀ z ∈ U, 0 < (Q z).re := by
  intro v hv
  by_contra! bad
  obtain ⟨z,hz,nz,zero,small⟩ := first
    (p := fun x => (Q x).re) (Complex.continuous_re.comp_continuousOn hq.continuousOn)
    (by simp [q0]) v hv bad
  have hd := hq.differentiableAt (isOpen_ball.mem_nhds hz)
  have im := contact Q z hd zero small
  rw [eq z hz] at im
  simp only [Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_im,zero,mul_zero,zero_mul,add_zero,sub_zero] at im
  have qz : Q z = 0 := Complex.ext zero (by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp im).resolve_left hb.ne')).resolve_left (fp z hz).ne')
  have dz : z*deriv Q z = -(b:ℂ) := by rw [eq z hz,qz]; ring
  let f := fun x : ℂ => Q (x*z)
  let w := fun x : ℂ => (1-f x)/(1+f x)
  have sub : Set.MapsTo (fun x : ℂ => x*z) U U := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (mem_ball_zero_iff.mp hx).le).trans_lt
      (mem_ball_zero_iff.mp hz)
  have hf : DifferentiableOn ℂ f U := hq.comp (differentiableOn_id.mul_const z) sub
  have sm : ∀ x ∈ U, 0 ≤ (f x).re := by
    intro x hx
    apply small
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le
  have ne : ∀ x ∈ U, 1+f x ≠ 0 := by
    intro x hx h
    have re := congrArg Complex.re h
    simp at re
    linarith [sm x hx]
  have hw : disk w := by
    refine ⟨((differentiableOn_const _).sub hf).div ((differentiableOn_const _).add hf) ne,?_⟩
    intro x hx
    unfold w
    rw [norm_div,div_le_one (norm_pos_iff.mpr (ne x hx))]
    have id : ‖1+f x‖^2-‖1-f x‖^2 = 4*(f x).re := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
        Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im]
      ring
    nlinarith [sm x hx,norm_nonneg (1+f x),norm_nonneg (1-f x)]
  have fq : f 1 = 0 := by simp [f,qz]
  have fd : HasDerivAt f (-(b:ℂ)) 1 := by
    have h : HasDerivAt Q (deriv Q z) ((1:ℂ)*z) := by simpa using hd.hasDerivAt
    simpa only [Function.comp_def,one_mul,mul_comm (deriv Q z),dz,f]
      using h.comp (1:ℂ) ((hasDerivAt_id' (1:ℂ)).mul_const z)
  have wd : HasDerivAt w ((2*b:ℝ):ℂ) 1 := by
    have h := ((hasDerivAt_const (1:ℂ) (1:ℂ)).sub fd).div
      ((hasDerivAt_const (1:ℂ) (1:ℂ)).add fd) (by change 1+f 1 ≠ 0; simp [fq])
    convert h using 1
    simp [fq]
    ring
  have h := radial w hw (by simp [w,f,q0]) (by simp [w,fq]) _ wd
  linarith

/-! ### Powers and coefficients -/

theorem unpow (n : ℕ) : ∀ {q : ℂ → ℂ}, DifferentiableOn ℂ q U →
    (∀ z ∈ U, ‖z^n*q z‖ ≤ 1) → ∀ z ∈ U, ‖q z‖ ≤ 1 := by
  induction n with
  | zero => intro q _ h z hz; simpa using h z hz
  | succ n ih =>
    intro q hq h
    apply ih hq
    have hv : DifferentiableOn ℂ (fun z => z^n*q z) U := (differentiableOn_id.pow n).mul hq
    have hw : disk (fun z => z*(z^n*q z)) :=
      ⟨differentiableOn_id.mul hv, fun z hz => by
        have e := h z hz
        rwa [pow_succ',mul_assoc] at e⟩
    have hs := schwarz hw (by simp)
    have e : Set.EqOn (D (fun z => z*(z^n*q z))) (fun z => z^n*q z) U := by
      apply extend hs.1 hv
      intro z _
      rw [peel]
      simp
    intro z hz
    have b := hs.2 z hz
    rwa [e hz] at b

theorem cancel (n : ℕ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (h : ∀ z ∈ U, z^n*f z = z^n*g z) : Set.EqOn f g U := by
  apply extend hf hg
  intro z hz
  by_cases h0 : z = 0
  · simp [h0]
  rw [mul_left_cancel₀ (pow_ne_zero n h0) (h z hz)]

/-- The quotient by `z^n` of the Cayley transform. -/
theorem quotient {n : ℕ} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (pos : ∀ z ∈ U, 0 < (1+z^n*H z).re) :
    disk (fun z => H z/(1+z^n*H z+1)) := by
  have hq : DifferentiableOn ℂ (fun z => H z/(1+z^n*H z+1)) U :=
    hH.div (((differentiableOn_const _).add ((differentiableOn_id.pow n).mul hH)).add_const _)
      (fun z hz => (cayley _ (pos z hz)).1)
  refine ⟨hq,unpow n hq ?_⟩
  intro z hz
  have h := (cayley _ (pos z hz)).2
  rwa [show 1+z^n*H z-1 = z^n*H z by ring,mul_div_assoc] at h

theorem leading {n : ℕ} (hn : 1 ≤ n) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (pos : ∀ z ∈ U, 0 < (1+z^n*H z).re) : ‖H 0‖ ≤ 2 := by
  have h := (quotient hH pos).2 0 origin
  have n0 : n ≠ 0 := by omega
  simp only [ne_eq,n0,not_false_eq_true,zero_pow,zero_mul,add_zero] at h
  rw [show (1:ℂ)+1 = 2 by norm_num,norm_div,Complex.norm_ofNat,div_le_one (by norm_num)] at h
  exact h

theorem powDer {n : ℕ} (hn : 1 ≤ n) {P H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (e : ∀ z ∈ U, P z = 1+z^n*H z) {z : ℂ} (hz : z ∈ U) :
    z*deriv P z = z^n*((n:ℂ)*H z+z*deriv H z) := by
  have hd := ((hasDerivAt_pow n z).mul
    (hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_add 1
  have he : P =ᶠ[𝓝 z] fun z => 1+z^n*H z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht using e t ht
  have hd' : deriv P z = (n:ℂ)*z^(n-1)*H z+z^n*deriv H z := he.deriv_eq.trans hd.deriv
  rw [hd']
  have hp : z*z^(n-1) = z^n := mul_pow_sub_one (by omega) z
  linear_combination (n:ℂ)*H z*hp

theorem iterHolo {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (m : ℕ) :
    DifferentiableOn ℂ (D^[m] f) U := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact holo ih

theorem expand (f : ℂ → ℂ) (z : ℂ) (m : ℕ) :
    f z = (∑ k ∈ Finset.range m, D^[k] f 0*z^k)+z^m*D^[m] f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Function.iterate_succ_apply',pow_succ,mul_assoc,peel]
    linear_combination ih

/-- Vanishing of the coefficients `a_2, …, a_n` in terms of a factorization. -/
theorem factor {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (f0 : f 0 = 0) (f1 : deriv f 0 = 1)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (gap : ∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) (z : ℂ) :
    f z = z*(1+z^n*D^[n+1] f z) := by
  have h := expand f z (n+1)
  have s : (∑ k ∈ Finset.range (n+1), D^[k] f 0*z^k) = z := by
    rw [Finset.sum_eq_single 1]
    · simp [D,f1]
    · intro k hk h1
      rcases Nat.eq_zero_or_pos k with h0|h0
      · simp [h0,f0]
      rw [← taylor hp,gap k (by omega) (by have := Finset.mem_range.mp hk; omega),zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [s] at h
  linear_combination h

theorem dEqIter {f g : ℂ → ℂ} (e : Set.EqOn f g U) (m : ℕ) :
    Set.EqOn (D^[m] f) (D^[m] g) U := by
  induction m with
  | zero => exact e
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact dEq ih

theorem shift {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (c : ℂ) (m : ℕ) :
    Set.EqOn (D (fun z => c+z^(m+1)*h z)) (fun z => z^m*h z) U := by
  have h1 : DifferentiableOn ℂ (fun z => c+z^(m+1)*h z) U :=
    (differentiableOn_const _).add ((differentiableOn_id.pow _).mul hh)
  have h2 : DifferentiableOn ℂ (fun z => z^m*h z) U := (differentiableOn_id.pow m).mul hh
  apply extend (holo h1) h2
  intro z _
  rw [peel,zero_pow (by omega)]
  ring

theorem shifts {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (m j : ℕ) :
    Set.EqOn (D^[j] (fun z => z^(m+j)*h z)) (fun z => z^m*h z) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    refine Set.EqOn.trans (dEqIter ?_ j) ih
    have e := shift hh 0 (m+j)
    simp only [zero_add] at e
    exact e

/-- The coefficients of `z+z^(n+1) h(z)`. -/
theorem readoff {n : ℕ} (hn : 1 ≤ n) {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hh : DifferentiableOn ℂ h U) (e : ∀ z ∈ U, f z = z*(1+z^n*h z)) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt f p 0 ∧
      (∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) ∧ p.coeff (n+1) = h 0 := by
  obtain ⟨p,hp⟩ := hf.analyticOnNhd isOpen_ball 0 origin
  have d1 : Set.EqOn (D f) (fun z => 1+z^n*h z) U := by
    apply extend (holo hf) ((differentiableOn_const _).add ((differentiableOn_id.pow n).mul hh))
    intro z hz
    rw [peel,e z hz,e 0 origin]
    simp
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have d2 : Set.EqOn (D (D f)) (fun z => z^m*h z) U := (dEq d1).trans (shift hh 1 m)
  have all : ∀ i j, m = i+j → D^[j+2] f 0 = 0^i*h 0 := by
    intro i j hm
    rw [Function.iterate_add_apply]
    change D^[j] (D (D f)) 0 = _
    subst hm
    rw [dEqIter d2 j origin,shifts hh i j origin]
  refine ⟨p,hp,?_,?_⟩
  · intro k h2 hk
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    rw [taylor hp,all (m-j) j (by omega),zero_pow (by omega),zero_mul]
  · rw [taylor hp,all 0 m (by omega),pow_zero,one_mul]

/-! ### The upper bound -/

/-- Both positive functions attached to `f`, with their first free coefficient. -/
theorem pair {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (hc : Class a f)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (gap : ∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) :
    ∃ P G K : ℂ → ℂ, DifferentiableOn ℂ P U ∧ DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ K U ∧
      (∀ z ∈ U, z*deriv f z = f z*P z) ∧ (∀ z ∈ U, P z = 1+z^n*G z) ∧
      (∀ z ∈ U, 0 < (1+z^n*G z).re) ∧ (∀ z ∈ U, 0 < (1+z^n*K z).re) ∧
      (∀ z ∈ U, (1+z^n*K z)*P z = P z*P z+(a:ℂ)*(z*deriv P z)) ∧
      G 0 = (n:ℂ)*p.coeff (n+1) ∧ K 0 = (1+(n:ℂ)*(a:ℂ))*((n:ℂ)*p.coeff (n+1)) := by
  obtain ⟨P,hP,p0,pos,eq⟩ := inclusion hc
  obtain ⟨hf,f0,f1,dn,valid⟩ := hc
  have fe := factor hn f0 f1 hp gap
  have h0 : p.coeff (n+1) = D^[n+1] f 0 := taylor hp (n+1)
  have hh := iterHolo hf (n+1)
  generalize D^[n+1] f = h at fe h0 hh
  have zn : (0:ℂ)^n = 0 := zero_pow (by omega)
  let v := fun z => 1+z^n*h z
  have hv : DifferentiableOn ℂ v U :=
    (differentiableOn_const _).add ((differentiableOn_id.pow n).mul hh)
  have vn : ∀ z ∈ U, v z ≠ 0 := by
    intro z hz
    by_cases nz : z = 0
    · simp [v,nz,zn]
    have := (valid z hz nz).1
    rw [fe z] at this
    exact right_ne_zero_of_mul this
  have hh' : DifferentiableOn ℂ (fun z => z*deriv h z) U := differentiableOn_id.mul (hh.deriv isOpen_ball)
  let G := fun z => ((n:ℂ)*h z+z*deriv h z)/v z
  have hG : DifferentiableOn ℂ G U := (((differentiableOn_const _).mul hh).add hh').div hv vn
  have PG : ∀ z ∈ U, P z = 1+z^n*G z := by
    apply extend hP ((differentiableOn_const _).add ((differentiableOn_id.pow n).mul hG))
    intro z hz
    have hd : deriv f z = 1*v z+z*deriv v z := by
      rw [show f = fun z => z*v z from funext fe]
      exact ((hasDerivAt_id' z).mul
        (hv.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    have hvd := powDer hn (P := v) hh (fun _ _ => rfl) hz
    have e := eq z hz
    rw [hd,fe z] at e
    have vz := vn z hz
    have e' : z*(v z*P z) = z*(v z+z^n*((n:ℂ)*h z+z*deriv h z)) := by
      change z*(1*v z+z*deriv v z) = z*v z*P z at e
      linear_combination -e+z*hvd
    change z*P z = z*(1+z^n*G z)
    apply mul_left_cancel₀ vz
    unfold G
    field_simp
    linear_combination e'
  have pn : ∀ z ∈ U, P z ≠ 0 := by
    intro z hz h
    have bad := pos z hz
    simp [h] at bad
  let K := fun z => G z+(a:ℂ)*(((n:ℂ)*G z+z*deriv G z)/P z)
  have hK : DifferentiableOn ℂ K U := hG.add ((differentiableOn_const _).mul
    ((((differentiableOn_const _).mul hG).add
      (differentiableOn_id.mul (hG.deriv isOpen_ball))).div hP pn))
  have KJ : ∀ z ∈ U, 1+z^n*K z = P z+(a:ℂ)*(z*deriv P z/P z) := by
    intro z hz
    rw [powDer hn hG PG hz]
    have := PG z hz
    unfold K
    linear_combination -this
  have g0 : G 0 = (n:ℂ)*p.coeff (n+1) := by simp [G,v,zn,h0]
  refine ⟨P,G,K,hP,hG,hK,eq,PG,?_,?_,?_,g0,?_⟩
  · intro z hz
    rw [← PG z hz]
    exact pos z hz
  · intro z hz
    by_cases nz : z = 0
    · simp [nz,zn]
    rw [KJ z hz,← rewriteJ hf hP eq hz nz (dn z hz) (valid z hz nz).1]
    exact (valid z hz nz).2
  · intro z hz
    rw [KJ z hz]
    have := pn z hz
    field_simp
  · rw [← g0]
    simp only [K,p0,zero_mul,add_zero,div_one]
    ring

def radius (a : ℝ) (n : ℕ) : ℝ := 2/((n:ℝ)*max 1 |1+(n:ℝ)*a|)

theorem upper {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (hc : Class a f)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (gap : ∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) : ‖p.coeff (n+1)‖ ≤ radius a n := by
  obtain ⟨P,G,K,_,hG,hK,_,_,pG,pK,_,g0,k0⟩ := pair hn hc hp gap
  have b1 := leading hn hG pG
  have b2 := leading hn hK pK
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [g0,norm_mul,Complex.norm_natCast] at b1
  rw [k0,norm_mul,norm_mul,Complex.norm_natCast,
    show (1:ℂ)+(n:ℂ)*(a:ℂ) = ((1+(n:ℝ)*a:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs] at b2
  unfold radius
  rw [le_div_iff₀ (mul_pos np (lt_max_of_lt_left one_pos))]
  rcases max_cases (1:ℝ) |1+(n:ℝ)*a| with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> nlinarith

/-! ### Construction of functions -/

theorem antiderivative {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (b : ℝ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧ B 0 = 0 ∧ ∀ z ∈ U, deriv B z = (b:ℂ)*D F z := by
  have h : DifferentiableOn ℂ (fun z => (b:ℂ)*D F z) (ball 0 1) :=
    (differentiableOn_const _).mul (holo hf)
  obtain ⟨B,b0,d⟩ := h.isExactOn_ball.with_val_at 0 0
  exact ⟨B,fun z hz => (d z hz).differentiableAt.differentiableWithinAt,b0,
    fun z hz => (d z hz).deriv⟩

theorem powMem {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ U) : z^n ∈ U := by
  apply mem_ball_zero_iff.mpr
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

/-- From a solution at the parameter `n a` to a member of the class at `a`. -/
theorem lift {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P U)
    (p0 : P 0 = 1) (pn : ∀ z ∈ U, P z ≠ 0)
    (pos : ∀ z ∈ U, 0 < (P z+((n:ℂ)*(a:ℂ))*(z*deriv P z/P z)).re) :
    ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ), Class a f ∧ HasFPowerSeriesAt f p 0 ∧
      (∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) ∧ (n:ℂ)*p.coeff (n+1) = deriv P 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have z0 : (0:ℂ)^n = 0 := zero_pow (by omega)
  obtain ⟨C,hC,c0,dC⟩ := antiderivative hP (1/(n:ℝ))
  have maps : Set.MapsTo (fun z : ℂ => z^n) U U := fun z hz => powMem hn hz
  have hpw : DifferentiableOn ℂ (fun z : ℂ => z^n) U := differentiableOn_id.pow n
  let φ := fun x => Complex.exp (C x)
  have hφ : DifferentiableOn ℂ φ U := hC.cexp
  have φ0 : φ 0 = 1 := by simp [φ,c0]
  let R := fun z => P (z^n)
  have hR : DifferentiableOn ℂ R U := hP.comp hpw maps
  let f := fun z => z*φ (z^n)
  have hf : DifferentiableOn ℂ f U := differentiableOn_id.mul (hφ.comp hpw maps)
  have chain : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g U → ∀ z ∈ U,
      HasDerivAt (fun z => g (z^n)) (deriv g (z^n)*((n:ℂ)*z^(n-1))) z := by
    intro g hg z hz
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds (maps hz))).hasDerivAt).comp z
      (hasDerivAt_pow n z)
  have zz : ∀ z : ℂ, z*z^(n-1) = z^n := fun z => mul_pow_sub_one (by omega) z
  have dφ : ∀ z ∈ U, deriv φ z = φ z*(1/(n:ℂ)*D P z) := by
    intro z hz
    have h := (hC.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp.deriv
    rw [dC z hz] at h
    push_cast at h
    exact h
  have df : ∀ z ∈ U, deriv f z = φ (z^n)*R z := by
    intro z hz
    have h := ((hasDerivAt_id' z).mul (chain hφ z hz)).deriv
    have e := peel P (z^n)
    rw [p0] at e
    have h' : deriv f z = 1*φ (z^n)+z*(deriv φ (z^n)*((n:ℂ)*z^(n-1))) := h
    rw [h',dφ _ (maps hz)]
    have inv : 1/(n:ℂ)*(n:ℂ) = 1 := by field_simp
    change _ = φ (z^n)*P (z^n)
    linear_combination φ (z^n)*(1/(n:ℂ)*(n:ℂ))*D P (z^n)*zz z+φ (z^n)*z^n*D P (z^n)*inv+
      φ (z^n)*e
  have φn : ∀ z, φ z ≠ 0 := fun z => Complex.exp_ne_zero _
  have rel : ∀ z ∈ U, z*deriv f z = f z*R z := by
    intro z hz
    rw [df z hz,← mul_assoc]
  have dn : ∀ z ∈ U, deriv f z ≠ 0 :=
    fun z hz => (df z hz).symm ▸ mul_ne_zero (φn _) (pn _ (maps hz))
  have cls : Class a f := by
    refine ⟨hf,by simp [f],?_,dn,?_⟩
    · rw [df 0 origin]
      simp [R,z0,φ0,p0]
    intro z hz nz
    have fn : f z ≠ 0 := mul_ne_zero nz (φn _)
    refine ⟨fn,?_⟩
    rw [rewriteJ hf hR rel hz nz (dn z hz) fn]
    have h := pos _ (maps hz)
    have hd : deriv R z = deriv P (z^n)*((n:ℂ)*z^(n-1)) := (chain hP z hz).deriv
    rw [hd]
    convert h using 2
    change P (z^n)+(a:ℂ)*(z*(deriv P (z^n)*((n:ℂ)*z^(n-1)))/P (z^n)) =
      P (z^n)+(n:ℂ)*(a:ℂ)*(z^n*deriv P (z^n)/P (z^n))
    linear_combination (a:ℂ)*(n:ℂ)*deriv P (z^n)/P (z^n)*zz z
  let h := fun z => D φ (z^n)
  have hh : DifferentiableOn ℂ h U := (holo hφ).comp hpw maps
  obtain ⟨p,hp,gap,co⟩ := readoff hn hf hh (by
    intro z _
    have e := peel φ (z^n)
    rw [φ0] at e
    change z*φ (z^n) = z*(1+z^n*D φ (z^n))
    linear_combination -z*e)
  refine ⟨f,p,cls,hp,gap,?_⟩
  rw [co]
  change (n:ℂ)*D φ (0^n) = _
  rw [z0,D,dslope_same,dφ 0 origin,φ0,D,dslope_same]
  field_simp

theorem scale {c : ℂ} (hc : ‖c‖ ≤ 1) {z : ℂ} (hz : z ∈ U) : c*z ∈ U := by
  apply mem_ball_zero_iff.mpr
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz)

theorem lcDer {c : ℂ} (hc : ‖c‖ ≤ 1) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun z => L (c*z)) (2/(1-c*z)^2*c) z := by
  have h := (lDer (scale hc hz)).comp z ((hasDerivAt_id' z).const_mul c)
  rw [mul_one] at h
  exact h

theorem lcHolo {c : ℂ} (hc : ‖c‖ ≤ 1) : DifferentiableOn ℂ (fun z => L (c*z)) U :=
  fun _ hz => (lcDer hc hz).differentiableAt.differentiableWithinAt

/-- The range `-2 ≤ b ≤ 0`, where `P` itself may be prescribed. -/
theorem inner {b : ℝ} (hb : b ∈ Set.Icc (-2:ℝ) 0) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P U ∧ P 0 = 1 ∧ (∀ z ∈ U, P z ≠ 0) ∧
      (∀ z ∈ U, 0 < (P z+(b:ℂ)*(z*deriv P z/P z)).re) ∧ deriv P 0 = 2*c := by
  refine ⟨fun z => L (c*z),lcHolo hc,by simp [L],?_,?_,?_⟩
  · intro z hz
    exact div_ne_zero (den (scale hc hz)).2 (den (scale hc hz)).1
  · intro z hz
    obtain ⟨n,m⟩ := den (scale hc hz)
    have pos := lPos _ (scale hc hz)
    have ip : 0 < (L (c*z))⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos pos (Complex.normSq_pos.mpr (div_ne_zero m n))
    have id : z*deriv (fun z => L (c*z)) z/L (c*z) = (L (c*z)-(L (c*z))⁻¹)/2 := by
      rw [(lcDer hc hz).deriv,L]
      field_simp
      ring
    rw [id,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re,Complex.sub_re]
    obtain ⟨l,u⟩ := hb
    rcases u.eq_or_lt with rfl|h
    · simpa using pos
    nlinarith only [mul_nonneg (show 0 ≤ 2+b by linarith) pos.le,mul_neg_of_neg_of_pos h ip]
  · rw [(lcDer hc origin).deriv]
    simp

/-- The range `b < -2`, where the right-hand side is prescribed. -/
theorem outer {b : ℝ} (hb : b < -2) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P U ∧ P 0 = 1 ∧ (∀ z ∈ U, P z ≠ 0) ∧
      (∀ z ∈ U, 0 < (P z+(b:ℂ)*(z*deriv P z/P z)).re) ∧ (1+(b:ℂ))*deriv P 0 = 2*c := by
  let F := fun z => L (c*z)
  have hF : DifferentiableOn ℂ F U := lcHolo hc
  have f0 : F 0 = 1 := by simp [F,L]
  have fp : ∀ z ∈ U, 0 < (F z).re := fun z hz => lPos _ (scale hc hz)
  let l := 1/(-b)
  have bp : 0 < -b := by linarith
  have lp : 0 < l := by unfold l; positivity
  have lu : l < 1/2 := by unfold l; rw [div_lt_div_iff₀ bp (by norm_num)]; linarith
  have lb : (b:ℂ)*(l:ℂ) = -1 := by
    have : b*l = -1 := by
      have := div_mul_cancel₀ (1:ℝ) bp.ne'
      unfold l; linarith
    exact_mod_cast this
  obtain ⟨Q,hq,q0,eq⟩ := equation hF f0 lp lu
  have qp := positive lp lu hq q0 eq fp
  have nq : ∀ z ∈ U, Q z ≠ 0 := by
    intro z hz h
    have := qp z hz
    simp [h] at this
  have dP : ∀ z ∈ U, deriv (fun z => (Q z)⁻¹) z = -deriv Q z/Q z^2 := fun z hz =>
    ((hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv (nq z hz)).deriv
  refine ⟨fun z => (Q z)⁻¹,hq.inv nq,by simp [q0],fun z hz => inv_ne_zero (nq z hz),?_,?_⟩
  · intro z hz
    have e : (Q z)⁻¹+(b:ℂ)*(z*deriv (fun z => (Q z)⁻¹) z/(Q z)⁻¹) = F z := by
      rw [dP z hz]
      have := nq z hz
      field_simp
      linear_combination -(b:ℂ)*eq z hz-(F z*Q z-1)*lb
    rw [e]
    exact fp z hz
  · have hFQ : DifferentiableOn ℂ (fun z => F z*Q z) U := hF.mul hq
    have e := extend (hq.deriv isOpen_ball)
      (show DifferentiableOn ℂ (fun z => (l:ℂ)*D (fun z => F z*Q z) z) U from
        (differentiableOn_const _).mul (holo hFQ)) (by
      intro z hz
      have := peel (fun z => F z*Q z) z
      simp only [f0,q0,mul_one] at this
      linear_combination eq z hz-(l:ℂ)*this) origin
    have d := ((lcDer hc origin).mul (hq.differentiableAt near).hasDerivAt).deriv
    have d' : deriv (fun z => F z*Q z) 0 = 2*c+deriv Q 0 := by
      refine d.trans ?_
      simp [q0,L]
    simp only [D,dslope_same] at e
    rw [d'] at e
    rw [dP 0 origin,q0]
    linear_combination -(b:ℂ)*e-(2*c+deriv Q 0)*lb

/-- The attainable values of the coefficient of `z^(n+1)` under the gap. -/
def values (a : ℝ) (n : ℕ) : Set ℂ :=
  {c | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ), Class a f ∧ HasFPowerSeriesAt f p 0 ∧
    (∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) ∧ p.coeff (n+1) = c}

theorem coefficientDisk (a : ℝ) (ha : a ≤ 0) (n : ℕ) (hn : 1 ≤ n) :
    values a n = closedBall 0 (2/((n:ℝ)*max 1 |1+(n:ℝ)*a|)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have ba : (n:ℝ)*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos np.le ha
  apply Set.Subset.antisymm
  · rintro c ⟨f,p,hc,hp,gap,rfl⟩
    exact mem_closedBall_zero_iff.mpr (upper hn hc hp gap)
  intro c hc
  have hc := mem_closedBall_zero_iff.mp hc
  rw [le_div_iff₀ (mul_pos np (lt_max_of_lt_left one_pos))] at hc
  rcases le_or_gt (-2) ((n:ℝ)*a) with lo|lo
  · have m : max 1 |1+(n:ℝ)*a| = 1 := max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [m,mul_one] at hc
    have bound : ‖(n:ℂ)*c/2‖ ≤ 1 := by
      rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,div_le_one (by norm_num)]
      linarith
    obtain ⟨P,hP,p0,pn,pos,d⟩ := inner (b := (n:ℝ)*a) ⟨lo,ba⟩ bound
    push_cast at pos
    obtain ⟨f,p,cl,hp,gap,e⟩ := lift hn hP p0 pn pos
    refine ⟨f,p,cl,hp,gap,mul_left_cancel₀ nn ?_⟩
    rw [e,d]
    ring
  · have ab : |1+(n:ℝ)*a| = -(1+(n:ℝ)*a) := abs_of_neg (by linarith)
    have m : max 1 |1+(n:ℝ)*a| = -(1+(n:ℝ)*a) := by
      rw [ab]; exact max_eq_right (by linarith)
    rw [m] at hc
    have bound : ‖(1+(n:ℂ)*(a:ℂ))*((n:ℂ)*c)/2‖ ≤ 1 := by
      rw [show (1:ℂ)+(n:ℂ)*(a:ℂ) = ((1+(n:ℝ)*a:ℝ):ℂ) by push_cast; ring,norm_div,norm_mul,
        norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,ab,
        div_le_one (by norm_num)]
      linarith
    obtain ⟨P,hP,p0,pn,pos,d⟩ := outer lo bound
    push_cast at pos d
    obtain ⟨f,p,cl,hp,gap,e⟩ := lift hn hP p0 pn pos
    have bn : (1:ℂ)+(n:ℂ)*(a:ℂ) ≠ 0 := by
      have : 1+(n:ℝ)*a ≠ 0 := by linarith
      exact_mod_cast this
    refine ⟨f,p,cl,hp,gap,mul_left_cancel₀ nn (mul_left_cancel₀ bn ?_)⟩
    rw [e,d]
    ring

/-- Kazantsev's hypothesis: for `a < -1` and `a_2 = 0` the bound `1/|2a+1|` is attained. -/
theorem hypothesis (a : ℝ) (ha : a < -1) :
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      Class a f ∧ HasFPowerSeriesAt f p 0 ∧ p.coeff 2 = 0 ∧ v = ‖p.coeff 3‖} (1/|2*a+1|) := by
  have h := coefficientDisk a (by linarith) 2 (by norm_num)
  have ab : 1 ≤ |2*a+1| := le_abs.mpr (Or.inr (by linarith))
  have rr : 2/(((2:ℕ):ℝ)*max 1 |1+((2:ℕ):ℝ)*a|) = 1/|2*a+1| := by
    push_cast
    rw [show 1+2*a = 2*a+1 by ring,max_eq_right ab]
    field_simp
  rw [rr] at h
  have rp : 0 ≤ 1/|2*a+1| := div_nonneg zero_le_one (abs_nonneg _)
  generalize 1/|2*a+1| = r at h rp ⊢
  constructor
  · have mem : (r:ℂ) ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
    rw [← h] at mem
    obtain ⟨f,p,hc,hp,gap,e⟩ := mem
    refine ⟨f,p,hc,hp,gap 2 le_rfl le_rfl,?_⟩
    change p.coeff 3 = _ at e
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
  · rintro v ⟨f,p,hc,hp,g2,rfl⟩
    have mem : p.coeff 3 ∈ values a 2 := ⟨f,p,hc,hp,by
      intro k h1 h2
      obtain rfl : k = 2 := by omega
      exact g2,rfl⟩
    rw [h] at mem
    exact mem_closedBall_zero_iff.mp mem

/-! ### Uniqueness on the boundary circle -/

theorem monomial {n : ℕ} (hn : 1 ≤ n) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (pos : ∀ z ∈ U, 0 < (1+z^n*H z).re) (top : ‖H 0‖ = 2) :
    ∀ z ∈ U, (1+z^n*H z)*(1-H 0/2*z^n) = 1+H 0/2*z^n := by
  have hq := quotient hH pos
  have q0 : H 0/(1+0^n*H 0+1) = H 0/2 := by
    rw [zero_pow (by omega),zero_mul,add_zero]; norm_num
  have n1 : ‖H 0/2‖ = 1 := by rw [norm_div,top]; norm_num
  have hm : IsMaxOn (norm ∘ fun z => H z/(1+z^n*H z+1)) U 0 := by
    intro z hz
    change ‖_‖ ≤ ‖H 0/(1+0^n*H 0+1)‖
    rw [q0,n1]
    exact hq.2 z hz
  have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected isOpen_ball hq.1 origin hm
  intro z hz
  have h : H z/(1+z^n*H z+1) = H 0/2 := (e hz).trans q0
  rw [div_eq_iff (cayley _ (pos z hz)).1] at h
  linear_combination z^n*h

theorem same {n : ℕ} (hn : 1 ≤ n) {H K : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hK : DifferentiableOn ℂ K U) (pH : ∀ z ∈ U, 0 < (1+z^n*H z).re)
    (pK : ∀ z ∈ U, 0 < (1+z^n*K z).re) (e : H 0 = K 0) (top : ‖H 0‖ = 2) :
    ∀ z ∈ U, 1+z^n*H z = 1+z^n*K z := by
  intro z hz
  have h1 := monomial hn hH pH top z hz
  have h2 := monomial hn hK pK (e ▸ top) z hz
  rw [← e] at h2
  have b : ‖H 0/2‖ ≤ 1 := by rw [norm_div,top]; norm_num
  exact mul_right_cancel₀ (den (scale b (powMem hn hz))).1 (h1.trans h2.symm)

/-- `z f'/f` determines a normalized `f`. -/
theorem fromP {f g P : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (f1 : deriv f 0 = 1) (g1 : deriv g 0 = 1)
    (gn : ∀ z ∈ U, z ≠ 0 → g z ≠ 0)
    (ef : ∀ z ∈ U, z*deriv f z = f z*P z) (eg : ∀ z ∈ U, z*deriv g z = g z*P z) :
    Set.EqOn f g U := by
  have hu := holo hf
  have hv := holo hg
  have u0 : D f 0 = 1 := by rw [D,dslope_same,f1]
  have v0 : D g 0 = 1 := by rw [D,dslope_same,g1]
  have fu : ∀ z, f z = z*D f z := fun z => by rw [peel,f0,sub_zero]
  have gv : ∀ z, g z = z*D g z := fun z => by rw [peel,g0,sub_zero]
  have vn : ∀ z ∈ U, D g z ≠ 0 := by
    intro z hz
    by_cases h : z = 0
    · rw [h,v0]; exact one_ne_zero
    have := gn z hz h
    rw [gv z] at this
    exact right_ne_zero_of_mul this
  have dd : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ (D h) U → (∀ z, h z = z*D h z) →
      ∀ z ∈ U, deriv h z = D h z+z*deriv (D h) z := by
    intro h hh e z hz
    have := ((hasDerivAt_id' z).mul
      (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    rw [one_mul] at this
    refine Eq.trans ?_ this
    exact congrArg (fun k => deriv k z) (funext e)
  have wr : Set.EqOn (fun z => deriv (D f) z*D g z-D f z*deriv (D g) z) (fun _ => 0) U := by
    apply cancel 2 (((hu.deriv isOpen_ball).mul hv).sub (hu.mul (hv.deriv isOpen_ball)))
      (differentiableOn_const _)
    intro z hz
    have e1 := ef z hz
    have e2 := eg z hz
    rw [dd hu fu z hz,fu z] at e1
    rw [dd hv gv z hz,gv z] at e2
    change z^2*(deriv (D f) z*D g z-D f z*deriv (D g) z) = z^2*0
    linear_combination D g z*e1-D f z*e2
  have dq : Set.EqOn (deriv (fun z => D f z/D g z)) 0 U := by
    intro z hz
    have n := isOpen_ball.mem_nhds hz
    have h := ((hu.differentiableAt n).hasDerivAt.div (hv.differentiableAt n).hasDerivAt
      (vn z hz)).deriv
    refine h.trans ?_
    have w : deriv (D f) z*D g z-D f z*deriv (D g) z = 0 := wr hz
    rw [w,zero_div]
    rfl
  intro z hz
  have c : D f z/D g z = D f 0/D g 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected (hu.div hv vn) dq hz origin
  rw [u0,v0,div_one,div_eq_one_iff_eq (vn z hz)] at c
  rw [fu z,gv z,c]

/-- Below the threshold the differential expression determines `P`. -/
theorem fromF {a : ℝ} {n : ℕ} (ha : a ≤ 0) (out : (n:ℝ)*a < -2) {P R G S F : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P U) (hR : DifferentiableOn ℂ R U)
    (hG : DifferentiableOn ℂ G U) (hS : DifferentiableOn ℂ S U)
    (hF : DifferentiableOn ℂ F U) (f0 : F 0 = 1) (p0 : P 0 = 1) (r0 : R 0 = 1)
    (eP : ∀ z ∈ U, P z = 1+z^n*G z) (eR : ∀ z ∈ U, R z = 1+z^n*S z)
    (oP : ∀ z ∈ U, F z*P z = P z*P z+(a:ℂ)*(z*deriv P z))
    (oR : ∀ z ∈ U, F z*R z = R z*R z+(a:ℂ)*(z*deriv R z)) : Set.EqOn P R U := by
  let V := fun z => P z-R z
  have hV : DifferentiableOn ℂ V U := hP.sub hR
  have np : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h] at out; norm_num at out
    · exact h
  have all : ∀ m, n ≤ m → ∃ v : ℂ → ℂ, DifferentiableOn ℂ v U ∧ ∀ z ∈ U, V z = z^m*v z := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨fun z => G z-S z,hG.sub hS,?_⟩
      intro z hz
      change P z-R z = _
      rw [eP z hz,eR z hz]
      ring
    | succ m hm ih =>
      obtain ⟨v,hv,e⟩ := ih
      have dv : ∀ z ∈ U, z*(deriv P z-deriv R z) = z^m*((m:ℂ)*v z+z*deriv v z) := by
        intro z hz
        have n := isOpen_ball.mem_nhds hz
        have h := powDer (np.trans hm) (P := fun z => 1+V z) hv
          (fun z hz => by rw [e z hz]) hz
        rw [← h]
        congr 1
        exact (((hP.differentiableAt n).hasDerivAt.sub
          (hR.differentiableAt n).hasDerivAt).const_add 1).deriv.symm
      have hl : DifferentiableOn ℂ (fun z => F z*v z) U := hF.mul hv
      have hr : DifferentiableOn ℂ
          (fun z => (P z+R z)*v z+(a:ℂ)*((m:ℂ)*v z+z*deriv v z)) U :=
        ((hP.add hR).mul hv).add ((differentiableOn_const _).mul
          (((differentiableOn_const _).mul hv).add
            (differentiableOn_id.mul (hv.deriv isOpen_ball))))
      have q := cancel m hl hr (by
        intro z hz
        have e' : P z-R z = z^m*v z := e z hz
        linear_combination oP z hz-oR z hz+(a:ℂ)*dv z hz-(F z-P z-R z)*e') origin
      simp only [f0,p0,r0,zero_mul,add_zero] at q
      have ne : (1:ℂ)+(a:ℂ)*(m:ℂ) ≠ 0 := by
        have h1 : (n:ℝ) ≤ m := by exact_mod_cast hm
        have h2 := mul_le_mul_of_nonpos_right h1 ha
        have : (1:ℝ)+a*m ≠ 0 := by nlinarith
        exact_mod_cast this
      have v0 : v 0 = 0 := by
        apply (mul_eq_zero.mp _).resolve_left ne
        linear_combination -q
      refine ⟨D v,holo hv,?_⟩
      intro z hz
      rw [e z hz,pow_succ,mul_assoc,peel,v0,sub_zero]
  have av := hV.analyticOnNhd isOpen_ball
  obtain ⟨p,hp⟩ := av 0 origin
  have pz : p = 0 := by
    funext m
    apply FormalMultilinearSeries.coeff_eq_zero.mp
    obtain ⟨v,hv,e⟩ := all (n+m) (by omega)
    have hw : DifferentiableOn ℂ (fun z => z^n*v z) U := (differentiableOn_id.pow n).mul hv
    have e' : Set.EqOn V (fun z => z^(0+m)*(z^n*v z)) U := by
      intro z hz
      rw [e z hz]
      ring
    rw [taylor hp,(dEqIter e' m).trans (shifts hw 0 m) origin]
    simp [show n ≠ 0 by omega]
  have z0 := av.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected origin (hp.locally_zero_iff.mpr pz)
  intro z hz
  exact sub_eq_zero.mp (z0 hz)

/-- Each boundary value belongs to exactly one function on the disk. -/
theorem unique (a : ℝ) (ha : a ≤ 0) (n : ℕ) (hn : 1 ≤ n) {f g : ℂ → ℂ}
    (hf : Class a f) (hg : Class a g) {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (gp : ∀ k, 2 ≤ k → k ≤ n → p.coeff k = 0) (gq : ∀ k, 2 ≤ k → k ≤ n → q.coeff k = 0)
    (e : p.coeff (n+1) = q.coeff (n+1))
    (top : ‖p.coeff (n+1)‖ = 2/((n:ℝ)*max 1 |1+(n:ℝ)*a|)) : Set.EqOn f g U := by
  obtain ⟨P,G,K,hP,hG,hK,eP,fG,pG,pK,oP,g0,k0⟩ := pair hn hf hp gp
  obtain ⟨R,S,T,hR,hS,hT,eR,fS,pS,pT,oR,s0,t0⟩ := pair hn hg hq gq
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have mp : 0 < max 1 |1+(n:ℝ)*a| := lt_max_of_lt_left one_pos
  rw [eq_div_iff (mul_pos np mp).ne'] at top
  have PR : Set.EqOn P R U := by
    rcases le_or_gt (-2) ((n:ℝ)*a) with lo|lo
    · have ba : (n:ℝ)*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos np.le ha
      rw [max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩),mul_one] at top
      have t : ‖G 0‖ = 2 := by rw [g0,norm_mul,Complex.norm_natCast]; linarith
      intro z hz
      rw [fG z hz,fS z hz]
      exact same hn hG hS pG pS (by rw [g0,s0,e]) t z hz
    · have ab : |1+(n:ℝ)*a| = -(1+(n:ℝ)*a) := abs_of_neg (by linarith)
      have m : max 1 |1+(n:ℝ)*a| = |1+(n:ℝ)*a| := by rw [ab]; exact max_eq_right (by linarith)
      rw [m] at top
      have t : ‖K 0‖ = 2 := by
        rw [k0,show (1:ℂ)+(n:ℂ)*(a:ℂ) = ((1+(n:ℝ)*a:ℝ):ℂ) by push_cast; ring,norm_mul,
          norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
        linarith
      have eF := same hn hK hT pK pT (by rw [k0,t0,e]) t
      have z0 : (0:ℂ)^n = 0 := zero_pow (by omega)
      apply fromF ha lo hP hR hG hS (F := fun z => 1+z^n*K z)
        ((differentiableOn_const _).add ((differentiableOn_id.pow n).mul hK))
        (by simp [z0]) (by rw [fG 0 origin,z0]; simp) (by rw [fS 0 origin,z0]; simp) fG fS oP
      intro z hz
      rw [eF z hz]
      exact oR z hz
  exact fromP hf.1 hg.1 hf.2.1 hg.2.1 hf.2.2.1 hg.2.2.1 (fun z hz nz => (hg.2.2.2.2 z hz nz).1)
    eP (fun z hz => by rw [PR hz]; exact eR z hz)

end
end OAMD.Gap
