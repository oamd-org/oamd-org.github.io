import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# When one exact line search step is worst possible

`f` is `μ`-strongly convex with `L`-Lipschitz gradient `g` on a real inner product space, `0 < μ < L`,
`q = (L-μ)/(L+μ)`. The bound `f x₁ - f x⋆ ≤ q² (f x₀ - f x⋆)` for one exact line search step is due to
de Klerk, Glineur and Taylor. This file proves the bound again and determines what equality forces.
-/

namespace OAMD.LineSearch

open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Part 1. The normalised step (`μ = 1-q`, `L = 1+q`, minimiser at `0`) -/

section Normalised
variable {F : E → ℝ} {G : E → E} {q : ℝ}

-- Normalised first-order lower and upper models, m = 1-q, M = 1+q.
structure Models (F : E → ℝ) (G : E → E) (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  low : ∀ a b, F b + ⟪G b, a-b⟫ + (1-q)/2 * ⟪a-b, a-b⟫ ≤ F a
  up : ∀ a b, F a ≤ F b + ⟪G b, a-b⟫ + (1+q)/2 * ⟪a-b, a-b⟫

def B (q : ℝ) (u v : E) :=
  ⟪v,v⟫ + (1-q^2)*⟪u,u⟫ - 2*(1-q)*⟪u,v⟫

theorem interp (H : Models F G q) (a b : E) :
    B q (a-b) (G a-G b) ≤ 4*q*(F a-F b-⟪G b,a-b⟫) := by
  let z := a - (1/(2*q)) • (G a - G b - (1-q) • (a-b))
  have h := (H.low z b).trans (H.up z a)
  have hq := H.pos
  unfold z at h
  rw [sub_right_comm a _ a, sub_self, zero_sub] at h
  unfold B
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_right, real_inner_comm] at h ⊢
  field_simp at h
  apply le_of_mul_le_mul_left _ hq
  linarith only [h]

def r (x y g : E) := x - y - g
def s (q : ℝ) (x y h : E) := y - q^2 • x - h

theorem residual (H : Models F G q) (x y : E)
    (opt : G 0 = 0) (line : ⟪G y,x-y⟫ = 0) (orth : ⟪G y,G x⟫ = 0) :
    let u := r x y (G x)
    let w := s q x y (G y) + q • u
    ⟪w,w⟫ + 2*q*(1-q)*⟪u,u⟫ ≤ 4*q*(q^2*(F x - F 0) - (F y - F 0)) := by
  have hq := H.pos
  have hm := sub_pos.mpr H.lt
  have h1 := mul_le_mul_of_nonneg_left (interp H x y) hq.le
  have h2 := mul_le_mul_of_nonneg_left (interp H 0 x) (mul_pos hq hm).le
  have h3 := mul_le_mul_of_nonneg_left (interp H 0 y) hm.le
  dsimp only [r, s]
  simp only [B, opt, zero_sub, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_right, real_inner_comm] at h1 h2 h3 line orth ⊢
  linear_combination h1 + h2 + h3 + 4*q*orth - 4*q*(1-q)*line - 4*q^2*line

theorem contraction (H : Models F G q) (x y : E)
    (opt : G 0 = 0) (line : ⟪G y,x-y⟫ = 0) (orth : ⟪G y,G x⟫ = 0) :
    F y - F 0 ≤ q^2*(F x - F 0) := by
  have hp := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) H.pos) (sub_pos.mpr H.lt)
  have hr := residual H x y opt line orth
  have hn := le_trans (add_nonneg real_inner_self_nonneg
    (mul_nonneg hp.le real_inner_self_nonneg)) hr
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by linarith [H.pos]))

theorem tight (H : Models F G q) (x y : E)
    (opt : G 0 = 0) (line : ⟪G y,x-y⟫ = 0) (orth : ⟪G y,G x⟫ = 0)
    (eq : F y - F 0 = q^2*(F x - F 0)) :
    x - G x = y ∧ y - G y = q^2 • x := by
  have h := residual H x y opt line orth
  rw [eq, sub_self, mul_zero] at h
  have hp := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) H.pos) (sub_pos.mpr H.lt)
  have hu := le_trans (le_add_of_nonneg_left real_inner_self_nonneg) h
  have hr : r x y (G x) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hu hp) real_inner_self_nonneg
  have hw := le_trans (le_add_of_nonneg_right (mul_nonneg hp.le real_inner_self_nonneg)) h
  rw [hr, smul_zero, add_zero] at hw
  have hs : s q x y (G y) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hw real_inner_self_nonneg)
  unfold r at hr
  unfold s at hs
  rw [sub_right_comm] at hr hs
  exact ⟨sub_eq_zero.mp hr, sub_eq_zero.mp hs⟩

theorem quad_min (p A : ℝ) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ t*p + A*t^2) : p = 0 := by
  have ha : 0 < A+1 := by linarith
  have hx := h (-p/(A+1))
  field_simp at hx
  nlinarith only [hx, sq_nonneg p]

theorem stationary (H : Models F G q) (y d : E)
    (minim : ∀ t : ℝ, F y ≤ F (y + t • d)) : ⟪G y,d⟫ = 0 := by
  apply quad_min _ ((1+q)/2 * ⟪d,d⟫)
  · exact mul_nonneg (by linarith [H.pos]) real_inner_self_nonneg
  intro t
  have h := (minim t).trans (H.up _ y)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right] at h
  linarith only [h]

theorem lineConditions (H : Models F G q) (x y : E) (a : ℝ)
    (step : y = x - a • G x) (best : ∀ t : ℝ, F y ≤ F (x - t • G x)) :
    ⟪G y,x-y⟫ = 0 ∧ ⟪G y,G x⟫ = 0 := by
  have h : ⟪G y,G x⟫ = 0 := by
    apply stationary H
    intro t
    have hstep : y + t • G x = x - (a-t) • G x := by
      rw [step, sub_smul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    rw [hstep]
    exact best _
  refine ⟨?_, h⟩
  have hs : x-y = a • G x := by rw [step, sub_sub_cancel]
  rw [hs, real_inner_smul_right, h, mul_zero]

theorem exactRate (H : Models F G q) (opt : G 0 = 0) (x y : E) (a : ℝ)
    (step : y = x - a • G x) (best : ∀ t : ℝ, F y ≤ F (x - t • G x)) :
    F y - F 0 ≤ q^2*(F x - F 0) := by
  obtain ⟨h1,h2⟩ := lineConditions H x y a step best
  exact contraction H x y opt h1 h2

def T (G : E → E) (x : E) := x - G x
def D (x y : E) := ⟪x-y,x-y⟫

theorem lip (H : Models F G q) (a b : E) :
    D (T G a) (T G b) ≤ q^2 * D a b := by
  have h1 := interp H a b
  have h2 := interp H b a
  simp only [T, D, B, inner_sub_left, inner_sub_right, real_inner_comm] at h1 h2 ⊢
  linear_combination h1/2 + h2/2

def sat (G : E → E) (q : ℝ) (x : E) := ⟪T G x,T G x⟫ = q^2 * ⟪x,x⟫

theorem saturated (H : Models F G q) (opt : G 0 = 0)
    {x y : E} (hx : T G x = y) (hy : T G y = q^2 • x) :
    sat G q x ∧ sat G q y := by
  have h1 := lip H x 0
  have h2 := lip H y 0
  have h0 : T G 0 = 0 := by simp [T, opt]
  simp only [D, h0, sub_zero, hx, hy, real_inner_smul_left, real_inner_smul_right] at h1 h2
  have he : ⟪y,y⟫ = q^2 * ⟪x,x⟫ := by
    apply le_antisymm h1
    apply le_of_mul_le_mul_left _ (pow_pos H.pos 2)
    exact h2
  unfold sat
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right]
  exact ⟨he, by rw [he]⟩

theorem radial (H : Models F G q) (opt : G 0 = 0) {x : E} (h : sat G q x)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) : T G (c • x) = c • T G x := by
  have h0 : T G 0 = 0 := by simp [T, opt]
  have h1 := mul_le_mul_of_nonneg_left (lip H (c • x) 0) (sub_nonneg.mpr hc')
  have h2 := mul_le_mul_of_nonneg_left (lip H (c • x) x) hc
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  unfold sat at h
  simp only [D, h0, sub_zero, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm] at h1 h2 ⊢
  linear_combination h1 + h2 + (c^2-c)*h

theorem value (H : Models F G q) (opt : G 0 = 0) {x : E} (h : sat G q x) :
    2*(F x - F 0) = ⟪G x,x⟫ := by
  have h1 := interp H x 0
  have h2 := interp H 0 x
  simp only [sat, T, B, opt, zero_sub, sub_zero, inner_zero_left, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right, real_inner_comm] at h h1 h2 ⊢
  apply mul_left_cancel₀ H.pos.ne'
  linarith only [h, h1, h2]


theorem scaled (H : Models F G q) (opt : G 0 = 0) {x : E} (h : sat G q x)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    G (c • x) = c • G x ∧ F (c • x) - F 0 = c^2*(F x-F 0) := by
  have hr := radial H opt h c hc hc'
  have hg : G (c • x) = c • G x := by
    unfold T at hr
    rw [smul_sub] at hr
    exact sub_right_inj.mp hr
  have hs : sat G q (c • x) := by
    unfold sat at *
    rw [hr, real_inner_smul_left, real_inner_smul_right, h,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hv := value H opt hs
  rw [hg, real_inner_smul_left, real_inner_smul_right, ← value H opt h] at hv
  exact ⟨hg, by linarith only [hv]⟩

def Search (F : E → ℝ) (G : E → E) (x y : E) : Prop :=
  (∃ a : ℝ, y = x - a • G x) ∧ ∀ t : ℝ, F y ≤ F (x - t • G x)

theorem propagate (H : Models F G q) (opt : G 0 = 0)
    {x y z : E} (first : Search F G x y) (second : Search F G y z)
    (eq : F y-F 0 = q^2*(F x-F 0)) :
    T G x = y ∧ z = q^2 • x ∧ F z-F 0 = q^2*(F y-F 0) := by
  obtain ⟨⟨a,step⟩,best⟩ := first
  obtain ⟨⟨b,nextStep⟩,nextBest⟩ := second
  obtain ⟨line,orth⟩ := lineConditions H x y a step best
  obtain ⟨hx,hy⟩ := tight H x y opt line orth eq
  have hsat := (saturated H opt (x:=x) (y:=y) hx hy).1
  have hq : q^2 ≤ 1 := by nlinarith [H.pos, H.lt]
  obtain ⟨hg,hv⟩ := scaled H opt hsat (q^2) (sq_nonneg _) hq
  have h1 := nextBest 1
  rw [one_smul, hy] at h1
  have dz : z - q^2 • x = (1-b) • G y := by
    rw [nextStep, ← hy, sub_smul, one_smul, sub_sub_sub_cancel_left]
  have h2 := H.low z (q^2 • x)
  have ortho : ⟪G (q^2 • x),z-q^2 • x⟫ = 0 := by
    rw [hg, dz, real_inner_smul_left, real_inner_smul_right, real_inner_comm, orth]
    ring
  rw [ortho, add_zero] at h2
  have hz : z = q^2 • x := by
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (show 0 < (1-q)/2 by linarith [H.lt])
    linarith only [h1,h2]
  exact ⟨hx, hz, by rw [hz, hv, eq]; ring⟩

theorem orbit (H : Models F G q) (opt : G 0 = 0) (X : ℕ → E)
    (steps : ∀ k, Search F G (X k) (X (k+1)))
    (eq : F (X 1)-F 0 = q^2*(F (X 0)-F 0)) (k : ℕ) :
    X (k+1) = X k - G (X k) ∧ X (k+2) = q^2 • X k ∧
      F (X k)-F 0 = (q^2)^k*(F (X 0)-F 0) := by
  have sharp : ∀ j, F (X (j+1))-F 0 = q^2*(F (X j)-F 0) := by
    intro j
    induction j with
    | zero => exact eq
    | succ n ih => exact (propagate H opt (steps n) (steps (n+1)) ih).2.2
  obtain ⟨hs, ht, hm⟩ := propagate H opt (steps k) (steps (k+1)) (sharp k)
  refine ⟨hs.symm, ht, ?_⟩
  clear hs ht hm
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [sharp n, ih, pow_succ]; ring

theorem ray (H : Models F G q) (x y : E) (a : ℝ)
    (step : y = x - a • G x) (best : ∀ t : ℝ, 0 ≤ t → F y ≤ F (x - t • G x)) :
    Search F G x y := by
  refine ⟨⟨a,step⟩, ?_⟩
  intro t
  rcases le_total 0 t with h|h
  · exact best t h
  have h0 := best 0 le_rfl
  rw [zero_smul, sub_zero] at h0
  apply h0.trans
  apply le_trans _ (H.low _ x)
  have h1 : 0 ≤ ⟪G x,x-t • G x-x⟫ := by
    rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h real_inner_self_nonneg)
  exact le_trans (le_add_of_nonneg_right h1)
    (le_add_of_nonneg_right (mul_nonneg (by linarith [H.lt]) real_inner_self_nonneg))

/-! ### The forced rectangle, normalised -/

/-- The two axes of the rectangle, read off from the first two iterates. -/
noncomputable def axisP (q : ℝ) (x y : E) : E := (1/2 : ℝ) • (x + q⁻¹ • y)
noncomputable def axisR (q : ℝ) (x y : E) : E := (1/2 : ℝ) • (x - q⁻¹ • y)

theorem axis_sum (q : ℝ) (x y : E) : x = axisP q x y + axisR q x y := by
  unfold axisP axisR; module

theorem axis_diff {q : ℝ} (hq : q ≠ 0) (x y : E) : y = q • (axisP q x y - axisR q x y) := by
  have h : axisP q x y - axisR q x y = q⁻¹ • y := by unfold axisP axisR; module
  rw [h, smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- A vector that is a subgradient of a quadratic bowl touching zero vanishes. -/
theorem vec_zero {V : E} {K : ℝ} (hK : 0 ≤ K) (h : ∀ z : E, 0 ≤ ⟪V,z⟫ + K*⟪z,z⟫) : V = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply quad_min _ (K*⟪V,V⟫) (mul_nonneg hK real_inner_self_nonneg)
  intro t
  have := h (t • V)
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at this
  linarith

/-- Equality of the lengths and orthogonality, for the axes of a sharp step. -/
theorem axes_geometry (H : Models F G q) (opt : G 0 = 0) {p r : E}
    (orth : ⟪G (q • (p-r)), G (p+r)⟫ = 0)
    (hx : p+r - G (p+r) = q • (p-r)) (hy : q • (p-r) - G (q • (p-r)) = q^2 • (p+r)) :
    ⟪p,r⟫ = 0 ∧ (1-q)*‖p‖ = (1+q)*‖r‖ := by
  have hq := H.pos
  have hs := (saturated H opt hx hy).1
  have hpr : ⟪p,r⟫ = 0 := by
    unfold sat T at hs
    rw [hx] at hs
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at hs
    rw [real_inner_comm p r] at hs
    have : q^2 * ⟪p,r⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (pow_pos hq 2).ne'
  refine ⟨hpr, ?_⟩
  have h1 : G (p+r) = (1-q) • p + (1+q) • r := by
    rw [← sub_sub_cancel (p+r) (G (p+r)), hx]; module
  have h2 : G (q • (p-r)) = (q*(1-q)) • p - (q*(1+q)) • r := by
    rw [← sub_sub_cancel (q • (p-r)) (G (q • (p-r))), hy]; module
  rw [h1, h2] at orth
  simp only [inner_sub_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at orth
  rw [real_inner_comm p r, hpr, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at orth
  have h3 : q * (((1-q)*‖p‖)^2 - ((1+q)*‖r‖)^2) = 0 := by linear_combination orth
  have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hq.ne')
  exact (sq_eq_sq₀ (mul_nonneg (by linarith [H.lt]) (norm_nonneg _))
    (mul_nonneg (by linarith) (norm_nonneg _))).mp h4

theorem tightLow (H : Models F G q) (a b : E)
    (h : F a = F b + ⟪G b,a-b⟫ + (1-q)/2*⟪a-b,a-b⟫) : G a = G b + (1-q) • (a-b) := by
  apply sub_eq_zero.mp
  apply vec_zero H.pos.le
  intro z
  have h1 := H.low (a+z) b
  have h2 := H.up (a+z) a
  have e1 : a+z-b = (a-b)+z := by abel
  rw [add_sub_cancel_left] at h2
  rw [e1] at h1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left] at h h1 h2 ⊢
  rw [real_inner_comm a z, real_inner_comm b z] at h1
  linarith

theorem rectangle (H : Models F G q) {p r : E} (hpr : ⟪p,r⟫ = 0)
    (ray1 : ∀ c, 0 ≤ c → c ≤ 1 → G (c • (p+r)) = c • G (p+r) ∧
      F (c • (p+r)) - F 0 = c^2*(F (p+r) - F 0))
    (ray2 : ∀ c, 0 ≤ c → c ≤ 1 → G (c • (q • (p-r))) = c • G (q • (p-r)) ∧
      F (c • (q • (p-r))) - F 0 = c^2*(F (q • (p-r)) - F 0))
    (h1 : G (p+r) = (1-q) • p + (1+q) • r)
    (h2 : G (q • (p-r)) = (q*(1-q)) • p - (q*(1+q)) • r)
    (v1 : 2*(F (p+r) - F 0) = (1-q)*⟪p,p⟫ + (1+q)*⟪r,r⟫)
    (v2 : 2*(F (q • (p-r)) - F 0) = q^2*((1-q)*⟪p,p⟫ + (1+q)*⟪r,r⟫))
    (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : -q ≤ t) (ht' : t ≤ 1) :
    2*(F (s • p + t • r) - F 0) = (1-q)*s^2*⟪p,p⟫ + (1+q)*t^2*⟪r,r⟫ ∧
    G (s • p + t • r) = ((1-q)*s) • p + ((1+q)*t) • r := by
  have hq := H.pos
  have hrp : ⟪r,p⟫ = 0 := by rw [real_inner_comm, hpr]
  -- on every horizontal line there is a point where value and gradient are known
  have key : ∃ c : ℝ, G (c • p + t • r) = ((1-q)*c) • p + ((1+q)*t) • r ∧
      2*(F (c • p + t • r) - F 0) = (1-q)*c^2*⟪p,p⟫ + (1+q)*t^2*⟪r,r⟫ := by
    rcases le_total 0 t with h | h
    · obtain ⟨g1, f1⟩ := ray1 t h ht'
      refine ⟨t, ?_, ?_⟩
      · rw [← smul_add, g1, h1]; module
      · rw [← smul_add]; linear_combination 2*f1 + t^2*v1
    · have hc : 0 ≤ -t/q := div_nonneg (by linarith) hq.le
      have hc' : -t/q ≤ 1 := (div_le_one hq).mpr (by linarith)
      obtain ⟨g1, f1⟩ := ray2 (-t/q) hc hc'
      have hcq : (-t/q)*q = -t := div_mul_cancel₀ _ hq.ne'
      have e : (-t/q) • (q • (p-r)) = (-t) • p + t • r := by
        rw [smul_smul, hcq]; module
      rw [e] at g1 f1
      refine ⟨-t, ?_, ?_⟩
      · rw [g1, h2, smul_sub, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, hcq]; module
      · linear_combination 2*f1 + (-t/q)^2*v2 +
          ((-t/q)*q - t)*((1-q)*⟪p,p⟫ + (1+q)*⟪r,r⟫)*hcq
  obtain ⟨c, gc, fc⟩ := key
  obtain ⟨gs, fs⟩ := ray1 s hs hs'
  have lo := H.low (s • p + t • r) (c • p + t • r)
  have hi := H.up (s • p + t • r) (s • (p+r))
  have e1 : s • p + t • r - (c • p + t • r) = (s-c) • p := by module
  have e2 : s • p + t • r - s • (p+r) = (t-s) • r := by module
  rw [e1, gc] at lo
  rw [e2, gs, h1] at hi
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hpr, hrp] at lo hi
  have val : 2*(F (s • p + t • r) - F 0) = (1-q)*s^2*⟪p,p⟫ + (1+q)*t^2*⟪r,r⟫ := by
    apply le_antisymm
    · linear_combination 2*hi + 2*fs + s^2*v1
    · linear_combination 2*lo - fc
  refine ⟨val, ?_⟩
  have hg := tightLow H (s • p + t • r) (c • p + t • r) (by
    rw [e1, gc]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hrp]
    linear_combination (val - fc)/2)
  rw [hg, e1, gc]
  module

/-- Everything a sharp normalised step forces. -/
theorem sharpForces (H : Models F G q) (opt : G 0 = 0) {x y : E} (first : Search F G x y)
    (eq : F y-F 0 = q^2*(F x-F 0)) :
    let p := axisP q x y
    let r := axisR q x y
    ⟪p,r⟫ = 0 ∧ (1-q)*‖p‖ = (1+q)*‖r‖ ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -q ≤ t → t ≤ 1 →
      2*(F (s • p + t • r) - F 0) = (1-q)*s^2*⟪p,p⟫ + (1+q)*t^2*⟪r,r⟫ ∧
      G (s • p + t • r) = ((1-q)*s) • p + ((1+q)*t) • r := by
  intro p r
  have hx' : x = p + r := axis_sum q x y
  have hy' : y = q • (p - r) := axis_diff H.pos.ne' x y
  clear_value p r
  subst hx' hy'
  obtain ⟨⟨a,step⟩,best⟩ := first
  obtain ⟨line,orth⟩ := lineConditions H _ _ a step best
  obtain ⟨hx,hy⟩ := tight H _ _ opt line orth eq
  obtain ⟨s1,s2⟩ := saturated H opt hx hy
  obtain ⟨hpr, hb⟩ := axes_geometry H opt orth hx hy
  refine ⟨hpr, hb, ?_⟩
  have hrp : ⟪r,p⟫ = 0 := by rw [real_inner_comm, hpr]
  have h1 : G (p+r) = (1-q) • p + (1+q) • r := by
    rw [← sub_sub_cancel (p+r) (G (p+r)), hx]; module
  have h2 : G (q • (p-r)) = (q*(1-q)) • p - (q*(1+q)) • r := by
    rw [← sub_sub_cancel (q • (p-r)) (G (q • (p-r))), hy]; module
  have v1 := value H opt s1
  rw [h1] at v1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, hpr, hrp] at v1
  intro s t hs hs' ht ht'
  exact rectangle H hpr (scaled H opt s1) (scaled H opt s2) h1 h2 (by linarith)
    (by linear_combination 2*eq + q^2*v1) s t hs hs' ht ht'

end Normalised

/-! ## Part 2. The function class -/

section Class
variable {f : E → ℝ} {g : E → E} {μ L : ℝ}

/-- Definition 1.1 of de Klerk, Glineur and Taylor: `f` is `L`-smooth and `μ`-strongly convex.
The vector field `g` is the gradient of `f`. -/
structure InClass (f : E → ℝ) (g : E → E) (μ L : ℝ) : Prop where
  gradient : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x
  convex : ConvexOn ℝ univ (fun x => f x - μ/2*‖x‖^2)
  lipschitz : ∀ x y, ‖g x - g y‖ ≤ L*‖x-y‖

/-- Quadratic lower and upper models at every point. -/
structure Between (f : E → ℝ) (g : E → E) (μ L : ℝ) : Prop where
  low : ∀ a b, f b + ⟪g b,a-b⟫ + μ/2*⟪a-b,a-b⟫ ≤ f a
  up : ∀ a b, f a ≤ f b + ⟪g b,a-b⟫ + L/2*⟪a-b,a-b⟫

theorem lowModel (h : InClass f g μ L) (a b : E) :
    f b + ⟪g b,a-b⟫ + μ/2*⟪a-b,a-b⟫ ≤ f a := by
  let φ : ℝ → ℝ := fun t => f (b + t • (a-b)) - μ/2*‖b + t • (a-b)‖^2
  have hc : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ c d hc hd hcd
    have := h.convex.2 (mem_univ (b + s • (a-b))) (mem_univ (b + t • (a-b))) hc hd hcd
    have e : c • (b + s • (a-b)) + d • (b + t • (a-b)) = b + (c • s + d • t) • (a-b) := by
      have : d = 1 - c := by linarith
      subst this
      simp only [smul_eq_mul]; module
    rw [e] at this
    exact this
  have hl : HasDerivAt (fun t : ℝ => b + t • (a-b)) (a-b) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (a-b)).const_add b
  have hf : HasDerivAt (fun t : ℝ => f (b + t • (a-b))) ⟪g b,a-b⟫ 0 := by
    have h0 : HasFDerivAt f (innerSL ℝ (g b)) (b + (0:ℝ) • (a-b)) := by
      simpa using h.gradient b
    have h1 := h0.comp_hasDerivAt (0:ℝ) hl
    rwa [innerSL_apply_apply] at h1
  have hn : HasDerivAt (fun t : ℝ => μ/2*‖b + t • (a-b)‖^2) (μ*⟪b,a-b⟫) 0 := by
    have e : (fun t : ℝ => μ/2*‖b + t • (a-b)‖^2) =
        fun t : ℝ => μ/2*(⟪b,b⟫ + t*(2*⟪b,a-b⟫) + t^2*⟪a-b,a-b⟫) := by
      funext t
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm b (a-b)]
      ring
    rw [e]
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (2*⟪b,a-b⟫)).const_add ⟪b,b⟫
    have h2 := (hasDerivAt_pow 2 (0:ℝ)).mul_const ⟪a-b,a-b⟫
    have h3 := (h1.add h2).const_mul (μ/2)
    convert h3 using 1
    norm_num; ring
  have hd : HasDerivAt φ (⟪g b,a-b⟫ - μ*⟪b,a-b⟫) 0 := hf.sub hn
  have hs := hc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at hs
  simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hs
  have e : ‖a‖^2 = ‖b‖^2 + 2*⟪b,a-b⟫ + ⟪a-b,a-b⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm b a]; ring
  rw [e] at hs
  linarith

/-- The upper model with `L/2 + e` in place of `L/2`. -/
def Upper (f : E → ℝ) (g : E → E) (L e : ℝ) :=
  ∀ a b, f a ≤ f b + ⟪g b,a-b⟫ + (L/2 + e)*⟪a-b,a-b⟫

theorem upperInner (h : InClass f g μ L) (x y : E) : ⟪g x-g y,x-y⟫ ≤ L*⟪x-y,x-y⟫ := by
  apply (real_inner_le_norm _ _).trans
  rw [real_inner_self_eq_norm_mul_norm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.lipschitz x y) (norm_nonneg _)

theorem halve (h : InClass f g μ L) (e : ℝ) (u : Upper f g L e) : Upper f g L (e/2) := by
  intro a b
  let z := (1/2 : ℝ) • (a+b)
  have h1 := u a z
  have h2 := u z b
  have h3 := upperInner h z b
  have ha : a-z = (1/2:ℝ) • (a-b) := by unfold z; module
  have hb : z-b = (1/2:ℝ) • (a-b) := by unfold z; module
  rw [ha] at h1
  rw [hb] at h2 h3
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right] at h1 h2 h3 ⊢
  linear_combination h1 + h2 + h3

theorem between (h : InClass f g μ L) (hμ : 0 < μ) : Between f g μ L := by
  refine ⟨lowModel h, ?_⟩
  have start : Upper f g L (L/2) := by
    intro a b
    have h1 := lowModel h b a
    rw [← neg_sub a b, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg] at h1
    have h2 := upperInner h a b
    rw [inner_sub_left] at h2
    have h3 := mul_nonneg hμ.le (show 0 ≤ ⟪a-b,a-b⟫ from real_inner_self_nonneg)
    linarith
  have hu : ∀ n : ℕ, Upper f g L (L/2/2^n) := by
    intro n
    induction n with
    | zero => simpa using start
    | succ n ih =>
      have := halve h _ ih
      rwa [div_div, ← pow_succ] at this
  intro a b
  have lim : Filter.Tendsto (fun n : ℕ => f b + ⟪g b,a-b⟫ + (L/2 + L/2/2^n)*⟪a-b,a-b⟫)
      Filter.atTop (nhds (f b + ⟪g b,a-b⟫ + (L/2 + 0)*⟪a-b,a-b⟫)) := by
    apply Filter.Tendsto.const_add
    apply Filter.Tendsto.mul_const
    apply Filter.Tendsto.const_add
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).const_mul (L/2)
    simpa [div_eq_mul_inv] using this
  rw [add_zero] at lim
  exact ge_of_tendsto' lim (fun n => hu n a b)

/-- Conversely, the two quadratic models give membership in the class. -/
theorem ofBetween (h : Between f g μ L) (hμ : 0 < μ) (hL : μ < L) : InClass f g μ L := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hO : (fun z => f z - f x - ⟪g x,z-x⟫) =O[nhds x] fun z => ‖z-x‖^2 := by
      apply Asymptotics.IsBigO.of_bound (L/2)
      filter_upwards with z
      have h1 := h.low z x
      have h2 := h.up z x
      rw [real_inner_self_eq_norm_sq] at h1 h2
      have h3 := mul_nonneg hμ.le (sq_nonneg ‖z-x‖)
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (sq_nonneg _)]
      linarith
    have h0 : HasFDerivAt (fun z => f z - f x - ⟪g x,z-x⟫) (0 : E →L[ℝ] ℝ) x :=
      hO.hasFDerivAt one_lt_two
    have h1 : HasFDerivAt (fun z => ⟪g x,z-x⟫) (innerSL ℝ (g x)) x := by
      have h2 : HasFDerivAt (fun z : E => innerSL ℝ (g x) z - ⟪g x,x⟫) (innerSL ℝ (g x)) x := by
        have h3 : HasFDerivAt (innerSL ℝ (g x)) (innerSL ℝ (g x)) x :=
          ContinuousLinearMap.hasFDerivAt _
        exact h3.sub_const _
      convert h2 using 1
      funext z
      rw [inner_sub_right, innerSL_apply_apply]
    have h2 := (h0.add h1).add_const (f x)
    convert h2 using 1
    · funext z; simp only [Pi.add_apply]; ring
    · simp
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hb' : b = 1 - a := by linarith
    have h1 := mul_le_mul_of_nonneg_left (h.low x (a • x + b • y)) ha
    have h2 := mul_le_mul_of_nonneg_left (h.low y (a • x + b • y)) hb
    have e1 : x - (a • x + b • y) = b • (x-y) := by subst hb'; module
    have e2 : y - (a • x + b • y) = (-a) • (x-y) := by subst hb'; module
    rw [e1] at h1
    rw [e2] at h2
    simp only [← real_inner_self_eq_norm_sq, smul_eq_mul]
    generalize f (a • x + b • y) = c at *
    generalize g (a • x + b • y) = w at *
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at h1 h2 ⊢
    rw [real_inner_comm x y] at h1 h2 ⊢
    subst hb'
    linear_combination h1 + h2
  · intro x y
    -- cocoercivity through one auxiliary point in each direction
    have key : ∀ a b : E, ‖g a - g b - μ • (a-b)‖^2 ≤
        2*(L-μ)*(f a - f b - ⟪g b,a-b⟫ - μ/2*⟪a-b,a-b⟫) := by
      intro a b
      have hd : 0 < L-μ := sub_pos.mpr hL
      let V := g a - g b - μ • (a-b)
      let z := a - (1/(L-μ)) • V
      have h1 := h.low z b
      have h2 := h.up z a
      have e1 : z - b = (a-b) - (1/(L-μ)) • V := by unfold z; abel
      have e2 : z - a = -((1/(L-μ)) • V) := by unfold z; abel
      have hV : ⟪V,V⟫ = ⟪g a,V⟫ - ⟪g b,V⟫ - μ*⟪a-b,V⟫ := by
        conv_lhs => unfold V
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
      rw [e1] at h1
      rw [e2] at h2
      have h3 := h1.trans h2
      simp only [inner_sub_left (a-b), inner_sub_right _ (a-b), inner_neg_left, inner_neg_right,
        real_inner_smul_left, real_inner_smul_right] at h3
      rw [real_inner_comm (a-b) V] at h3
      change ‖V‖^2 ≤ _
      rw [← real_inner_self_eq_norm_sq]
      generalize ⟪a-b,a-b⟫ = u at *
      generalize ⟪V,V⟫ = v at *
      generalize ⟪a-b,V⟫ = w at *
      have h4 : f b + ⟪g b,a-b⟫ + μ/2*u + 1/(2*(L-μ))*v ≤ f a := by
        have e : 1/(2*(L-μ))*v = 1/(L-μ)*v - (L-μ)/2*(1/(L-μ)*(1/(L-μ)*v)) := by
          field_simp; ring
        rw [e]
        have e3 : 1/(L-μ)*v = 1/(L-μ)*⟪g a,V⟫ - 1/(L-μ)*⟪g b,V⟫ - μ*(1/(L-μ)*w) := by
          rw [hV]; ring
        linear_combination h3 + e3
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*(L-μ) by linarith)
      have e4 : 2*(L-μ)*(1/(2*(L-μ))*v) = v := by field_simp
      linarith
    have h1 := key x y
    have h2 := key y x
    have e : g y - g x - μ • (y-x) = -(g x - g y - μ • (x-y)) := by module
    rw [e, norm_neg, ← neg_sub x y, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg] at h2
    let V := g x - g y - μ • (x-y)
    have h3 : ‖V‖^2 ≤ (L-μ)*⟪V,x-y⟫ := by
      have hv : ⟪V,x-y⟫ = ⟪g x,x-y⟫ - ⟪g y,x-y⟫ - μ*⟪x-y,x-y⟫ := by
        unfold V; rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
      rw [hv]
      change ‖V‖^2 ≤ _ at h1
      change ‖V‖^2 ≤ _ at h2
      linarith
    have h4 := mul_le_mul_of_nonneg_left (real_inner_le_norm V (x-y)) (sub_pos.mpr hL).le
    have h5 : ‖V‖ ≤ (L-μ)*‖x-y‖ := by
      rcases (norm_nonneg V).eq_or_lt with h0 | h0
      · rw [← h0]; exact mul_nonneg (sub_pos.mpr hL).le (norm_nonneg _)
      · apply le_of_mul_le_mul_left _ h0
        nlinarith
    calc ‖g x - g y‖ = ‖V + μ • (x-y)‖ := by unfold V; rw [sub_add_cancel]
      _ ≤ ‖V‖ + ‖μ • (x-y)‖ := norm_add_le _ _
      _ ≤ (L-μ)*‖x-y‖ + μ*‖x-y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ.le]; linarith
      _ = L*‖x-y‖ := by ring

/-! ## Part 3. Sharp steps in the original coordinates -/

/-- `y` is obtained from `x` by an exact search along the negative gradient ray. -/
def ExactStep (f : E → ℝ) (g : E → E) (x y : E) : Prop :=
  (∃ a : ℝ, y = x - a • g x) ∧ ∀ t : ℝ, 0 ≤ t → f y ≤ f (x - t • g x)

/-- One nonstationary exact step from `x₀` to `x₁` that attains the worst-case bound. -/
structure SharpStep (f : E → ℝ) (g : E → E) (μ L : ℝ) (xs x₀ x₁ : E) : Prop where
  cls : InClass f g μ L
  minimiser : ∀ z, f xs ≤ f z
  nonstationary : g x₀ ≠ 0
  step : ExactStep f g x₀ x₁
  sharp : f x₁ - f xs = ((L-μ)/(L+μ))^2*(f x₀ - f xs)

def shifted (f : E → ℝ) (o : E) (t : ℝ) (x : E) := t * f (x+o)
def grad (g : E → E) (o : E) (t : ℝ) (x : E) := t • g (x+o)

theorem oneSub (hμ : 0 < μ) (hL : μ < L) : 1-(L-μ)/(L+μ) = 2/(L+μ)*μ := by
  have : 0 < L+μ := by linarith
  field_simp; ring

theorem oneAdd (hμ : 0 < μ) (hL : μ < L) : 1+(L-μ)/(L+μ) = 2/(L+μ)*L := by
  have : 0 < L+μ := by linarith
  field_simp; ring

theorem normalize (h : Between f g μ L) (hμ : 0 < μ) (hL : μ < L) (o : E) :
    Models (shifted f o (2/(L+μ))) (grad g o (2/(L+μ))) ((L-μ)/(L+μ)) := by
  have hp : 0 < L+μ := by linarith
  have ht : 0 < 2/(L+μ) := by positivity
  refine ⟨div_pos (sub_pos.mpr hL) hp, (div_lt_one hp).mpr (by linarith), ?_, ?_⟩
  · intro a b
    have hl := mul_le_mul_of_nonneg_left (h.low (a+o) (b+o)) ht.le
    rw [add_sub_add_right_eq_sub] at hl
    unfold shifted grad
    rw [oneSub hμ hL,real_inner_smul_left]
    linarith only [hl]
  · intro a b
    have hl := mul_le_mul_of_nonneg_left (h.up (a+o) (b+o)) ht.le
    rw [add_sub_add_right_eq_sub] at hl
    unfold shifted grad
    rw [oneAdd hμ hL,real_inner_smul_left]
    linarith only [hl]

theorem gradZero (h : Between f g μ L) (hL : 0 < L) {o : E} (best : ∀ z, f o ≤ f z) : g o = 0 := by
  apply vec_zero (half_pos hL).le
  intro z
  have h1 := (best (o+z)).trans (h.up (o+z) o)
  rw [add_sub_cancel_left] at h1
  linarith

theorem searchOf (h : Between f g μ L) (hμ : 0 < μ) (hL : μ < L) (o : E) {x y : E}
    (st : ExactStep f g x y) :
    Search (shifted f o (2/(L+μ))) (grad g o (2/(L+μ))) (x-o) (y-o) := by
  have ht : 0 < 2/(L+μ) := div_pos (by norm_num) (by linarith)
  obtain ⟨⟨a, step⟩, best⟩ := st
  apply ray (normalize h hμ hL o) _ _ (a/(2/(L+μ)))
  · unfold grad
    rw [sub_add_cancel, smul_smul, div_mul_cancel₀ _ ht.ne', sub_right_comm x o, step]
  · intro s hs
    unfold shifted grad
    rw [sub_add_cancel,sub_add_cancel,smul_smul, sub_add_eq_add_sub,sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (best _ (mul_nonneg hs ht.le)) ht.le

/-- The bound of de Klerk, Glineur and Taylor (their Theorem 1.2), for a line or a ray search. -/
theorem bound (hμ : 0 < μ) (hL : μ < L) (hf : InClass f g μ L) {xs x₀ x₁ : E}
    (best : ∀ z, f xs ≤ f z) (st : ExactStep f g x₀ x₁) :
    f x₁ - f xs ≤ ((L-μ)/(L+μ))^2*(f x₀ - f xs) := by
  have h := between hf hμ
  have ht : 0 < 2/(L+μ) := div_pos (by norm_num) (by linarith)
  have opt : grad g xs (2/(L+μ)) 0 = 0 := by
    unfold grad; rw [zero_add, gradZero h (hμ.trans hL) best, smul_zero]
  obtain ⟨⟨a, e⟩, b⟩ := searchOf h hμ hL xs st
  have hh := exactRate (normalize h hμ hL xs) opt _ _ a e b
  simp only [shifted,sub_add_cancel,zero_add] at hh
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh]

/-- What a sharp step forces: the first two iterates span a rectangle with sides `p`, `r`
on which `f` and its gradient are those of one fixed quadratic. -/
theorem forced (hμ : 0 < μ) (hL : μ < L) {xs x₀ x₁ : E} (h : SharpStep f g μ L xs x₀ x₁) :
    let q := (L-μ)/(L+μ)
    let p := axisP q (x₀-xs) (x₁-xs)
    let r := axisR q (x₀-xs) (x₁-xs)
    x₀ = xs + p + r ∧ x₁ = xs + q • (p - r) ∧ p ≠ 0 ∧ ⟪p,r⟫ = 0 ∧ μ*‖p‖ = L*‖r‖ ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -q ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 ∧
      g (xs + s • p + t • r) = (μ*s) • p + (L*t) • r := by
  intro q p r
  have hb := between h.cls hμ
  have hp : 0 < L+μ := by linarith
  have ht : 0 < 2/(L+μ) := by positivity
  have hq : 0 < q := div_pos (sub_pos.mpr hL) hp
  have g0 := gradZero hb (hμ.trans hL) h.minimiser
  have opt : grad g xs (2/(L+μ)) 0 = 0 := by unfold grad; rw [zero_add, g0, smul_zero]
  have heq : shifted f xs (2/(L+μ)) (x₁-xs) - shifted f xs (2/(L+μ)) 0 =
      ((L-μ)/(L+μ))^2*(shifted f xs (2/(L+μ)) (x₀-xs) - shifted f xs (2/(L+μ)) 0) := by
    simp only [shifted,sub_add_cancel,zero_add, ← mul_sub]
    rw [h.sharp]; ring
  obtain ⟨hpr, hlen, hrect⟩ := sharpForces (normalize hb hμ hL xs) opt
    (searchOf hb hμ hL xs h.step) heq
  change ⟪p,r⟫ = 0 at hpr
  change (1-(L-μ)/(L+μ))*‖p‖ = (1+(L-μ)/(L+μ))*‖r‖ at hlen
  rw [oneSub hμ hL, oneAdd hμ hL, mul_assoc, mul_assoc] at hlen
  have hbal : μ*‖p‖ = L*‖r‖ := mul_left_cancel₀ ht.ne' hlen
  have main : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -q ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 ∧
      g (xs + s • p + t • r) = (μ*s) • p + (L*t) • r := by
    intro s t hs hs' h1 h2
    obtain ⟨v, w⟩ := hrect s t hs hs' h1 h2
    change 2*(shifted f xs (2/(L+μ)) (s • p + t • r) - _) =
      (1-(L-μ)/(L+μ))*s^2*⟪p,p⟫ + (1+(L-μ)/(L+μ))*t^2*⟪r,r⟫ at v
    change grad g xs (2/(L+μ)) (s • p + t • r) =
      ((1-(L-μ)/(L+μ))*s) • p + ((1+(L-μ)/(L+μ))*t) • r at w
    have e : s • p + t • r + xs = xs + s • p + t • r := by abel
    rw [oneSub hμ hL, oneAdd hμ hL, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at v
    rw [oneSub hμ hL, oneAdd hμ hL] at w
    simp only [shifted, grad, e, zero_add] at v w
    constructor
    · apply mul_left_cancel₀ ht.ne'
      linear_combination v/2
    · apply smul_right_injective E ht.ne'
      change (2/(L+μ)) • g (xs + s • p + t • r) = (2/(L+μ)) • ((μ*s) • p + (L*t) • r)
      rw [w]; module
  have hx0 : x₀ = xs + p + r := by
    have := axis_sum q (x₀-xs) (x₁-xs)
    rw [add_assoc, ← sub_eq_iff_eq_add']; exact this
  refine ⟨hx0, ?_, ?_, hpr, hbal, main⟩
  · have := axis_diff hq.ne' (x₀-xs) (x₁-xs)
    rw [← sub_eq_iff_eq_add']; exact this
  · intro hz
    have hr : r = 0 := by
      rw [hz, norm_zero, mul_zero] at hbal
      exact norm_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left (hμ.trans hL).ne')
    apply h.nonstationary
    rw [hx0, hz, hr, add_zero, add_zero, g0]

/-- Once one step is sharp, every later exact step is sharp and the whole orbit is known. -/
theorem forever (hμ : 0 < μ) (hL : μ < L) (X : ℕ → E) {xs : E}
    (h : SharpStep f g μ L xs (X 0) (X 1)) (steps : ∀ k, ExactStep f g (X k) (X (k+1))) (k : ℕ) :
    let q := (L-μ)/(L+μ)
    X (k+1) = X k - (2/(L+μ)) • g (X k) ∧ X (k+2) - xs = q^2 • (X k - xs) ∧
      f (X k) - f xs = q^(2*k)*(f (X 0) - f xs) := by
  intro q
  have hb := between h.cls hμ
  have ht : 0 < 2/(L+μ) := div_pos (by norm_num) (by linarith)
  have opt : grad g xs (2/(L+μ)) 0 = 0 := by
    unfold grad; rw [zero_add, gradZero hb (hμ.trans hL) h.minimiser, smul_zero]
  obtain ⟨h1, h2, h3⟩ := orbit (normalize hb hμ hL xs) opt (fun j => X j - xs)
    (fun j => searchOf hb hμ hL xs (steps j)) (by
      simp only [shifted,sub_add_cancel,zero_add, ← mul_sub]
      rw [h.sharp]; ring) k
  refine ⟨?_, h2, ?_⟩
  · simp only [grad, sub_add_cancel] at h1
    rw [sub_right_comm] at h1
    exact sub_left_inj.mp h1
  · simp only [shifted, sub_add_cancel, zero_add, ← mul_sub] at h3
    apply mul_left_cancel₀ ht.ne'
    rw [h3, pow_mul]; ring

/-! ## Part 4. The converse -/

theorem tightLower (h : Between f g μ L) (hL : μ < L) (a b : E)
    (e : f a = f b + ⟪g b,a-b⟫ + μ/2*⟪a-b,a-b⟫) : g a = g b + μ • (a-b) := by
  apply sub_eq_zero.mp
  apply vec_zero (half_pos (sub_pos.mpr hL)).le
  intro z
  have h1 := h.low (a+z) b
  have h2 := h.up (a+z) a
  have e1 : a+z-b = (a-b)+z := by abel
  rw [add_sub_cancel_left] at h2
  rw [e1] at h1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left] at e h1 h2 ⊢
  rw [real_inner_comm a z, real_inner_comm b z] at h1
  linarith

theorem tightUpper (h : Between f g μ L) (hL : μ < L) (a b : E)
    (e : f a = f b + ⟪g b,a-b⟫ + L/2*⟪a-b,a-b⟫) : g a = g b + L • (a-b) := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply vec_zero (half_pos (sub_pos.mpr hL)).le
  intro z
  have h1 := h.up (a+z) b
  have h2 := h.low (a+z) a
  have e1 : a+z-b = (a-b)+z := by abel
  rw [add_sub_cancel_left] at h2
  rw [e1] at h1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left] at e h1 h2 ⊢
  rw [real_inner_comm a z, real_inner_comm b z] at h1
  linarith

theorem gradOnRectangle (h : Between f g μ L) (hL : μ < L) (hL' : 0 < L) {xs p r : E}
    (best : ∀ z, f xs ≤ f z) (hpr : ⟪p,r⟫ = 0) (q : ℝ)
    (val : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -q ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2)
    (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : -q ≤ t) (ht' : t ≤ 1) :
    g (xs + s • p + t • r) = (μ*s) • p + (L*t) • r := by
  have v0 := val 0 t le_rfl zero_le_one ht ht'
  have v1 := val s t hs hs' ht ht'
  rw [zero_smul, add_zero] at v0
  have hg : g (xs + t • r) = (L*t) • r := by
    have e : xs + t • r - xs = t • r := by abel
    have := tightUpper h hL (xs + t • r) xs (by
      rw [e, gradZero h hL' best, inner_zero_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, v0]; ring)
    rw [this, e, gradZero h hL' best, zero_add, smul_smul]
  have e : xs + s • p + t • r - (xs + t • r) = s • p := by abel
  have := tightLower h hL (xs + s • p + t • r) (xs + t • r) (by
    rw [e, hg, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm p r, hpr, real_inner_self_eq_norm_sq, v0, v1]; ring)
  rw [this, e, hg, smul_smul, add_comm]

/-- Values of the fixed quadratic on the rectangle make the step from its corner sharp. -/
theorem sufficient (hμ : 0 < μ) (hL : μ < L) (hf : InClass f g μ L) {xs p r : E}
    (best : ∀ z, f xs ≤ f z) (hp : p ≠ 0) (hpr : ⟪p,r⟫ = 0) (hlen : μ*‖p‖ = L*‖r‖)
    (val : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2) :
    SharpStep f g μ L xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) ∧
    ∀ y, ExactStep f g (xs + p + r) y → y = xs + ((L-μ)/(L+μ)) • (p - r) := by
  have h := between hf hμ
  have hs : 0 < L+μ := by linarith
  have ht : 0 < 2/(L+μ) := by positivity
  have hq : 0 < (L-μ)/(L+μ) := div_pos (sub_pos.mpr hL) hs
  have hq1 : (L-μ)/(L+μ) < 1 := (div_lt_one hs).mpr (by linarith)
  have m1 := oneSub hμ hL
  have m2 := oneAdd hμ hL
  generalize hqd : (L-μ)/(L+μ) = q at *
  generalize 2/(L+μ) = τ at *
  have G := gradOnRectangle h hL (hμ.trans hL) best hpr q val
  have gx := G 1 1 zero_le_one le_rfl (by linarith) le_rfl
  have gy := G q (-q) hq.le hq1.le le_rfl (by linarith)
  have vx := val 1 1 zero_le_one le_rfl (by linarith) le_rfl
  have vy := val q (-q) hq.le hq1.le le_rfl (by linarith)
  have ey : xs + q • p + (-q) • r = xs + q • (p - r) := by module
  rw [ey] at gy vy
  simp only [one_smul, mul_one] at gx vx
  have orth : ⟪g (xs + q • (p-r)), g (xs + p + r)⟫ = 0 := by
    rw [gx, gy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p r, hpr, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linear_combination q*(μ*‖p‖ + L*‖r‖)*hlen
  have estep : xs + q • (p-r) = xs + p + r - τ • g (xs + p + r) := by
    have e1 : q = 1 - τ*μ := by linarith
    have e2 : -q = 1 - τ*L := by linarith
    calc xs + q • (p-r) = xs + q • p + (-q) • r := by module
      _ = xs + (1-τ*μ) • p + (1-τ*L) • r := by rw [← e2, ← e1]
      _ = _ := by rw [gx]; module
  have low : ∀ t : ℝ, f (xs + q • (p-r)) + μ/2*⟪xs + p + r - t • g (xs + p + r) - (xs + q • (p-r)),
      xs + p + r - t • g (xs + p + r) - (xs + q • (p-r))⟫ ≤ f (xs + p + r - t • g (xs + p + r)) := by
    intro t
    have h1 := h.low (xs + p + r - t • g (xs + p + r)) (xs + q • (p-r))
    have e : xs + p + r - t • g (xs + p + r) - (xs + q • (p-r)) = (τ-t) • g (xs + p + r) := by
      rw [estep]; module
    have z : ⟪g (xs + q • (p-r)), xs + p + r - t • g (xs + p + r) - (xs + q • (p-r))⟫ = 0 := by
      rw [e, real_inner_smul_right, orth, mul_zero]
    rwa [z, add_zero] at h1
  refine ⟨⟨hf, best, ?_, ⟨⟨τ, estep⟩, ?_⟩, ?_⟩, ?_⟩
  · intro hz
    have h1 : ⟪g (xs+p+r), p⟫ = 0 := by rw [hz, inner_zero_left]
    rw [gx, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p r, hpr,
      mul_zero, add_zero] at h1
    exact hp (inner_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hμ.ne'))
  · intro t _
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hμ).le real_inner_self_nonneg))
      (low t)
  · rw [vx, vy, hqd]; ring
  · rintro y ⟨⟨a, hy⟩, hb⟩
    have h1 := low a
    have h2 := hb τ ht.le
    rw [← estep] at h2
    rw [← hy] at h1
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (half_pos hμ)
    linarith

/-- **Characterisation.** An exact step from a nonstationary point attains the worst-case bound
if and only if `f` is the extreme quadratic on a rectangle with a corner at `x₀`. -/
theorem characterisation (hμ : 0 < μ) (hL : μ < L) (hf : InClass f g μ L) {xs x₀ x₁ : E}
    (best : ∀ z, f xs ≤ f z) (hx : g x₀ ≠ 0) (st : ExactStep f g x₀ x₁) :
    f x₁ - f xs = ((L-μ)/(L+μ))^2*(f x₀ - f xs) ↔
    ∃ p r : E, x₀ = xs + p + r ∧ ⟪p,r⟫ = 0 ∧ μ*‖p‖ = L*‖r‖ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
        f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 := by
  constructor
  · intro e
    obtain ⟨h1, _, _, h2, h3, h4⟩ := forced hμ hL ⟨hf, best, hx, st, e⟩
    exact ⟨_, _, h1, h2, h3, fun s t a b c d => (h4 s t a b c d).1⟩
  · rintro ⟨p, r, h1, h2, h3, h4⟩
    have hp : p ≠ 0 := by
      intro hz
      rw [hz, norm_zero, mul_zero] at h3
      have hr := norm_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_left (hμ.trans hL).ne')
      apply hx
      rw [h1, hz, hr, add_zero, add_zero]
      exact gradZero (between hf hμ) (hμ.trans hL) best
    obtain ⟨h5, h6⟩ := sufficient hμ hL hf best hp h2 h3 h4
    subst h1
    rw [h6 x₁ st]
    exact h5.sharp

/-! ## Part 5. Nothing outside the rectangle is forced -/

/-- One-variable profiles: convex, with derivative `α` that is nondecreasing and `1`-Lipschitz. -/
structure Profile (A α : ℝ → ℝ) : Prop where
  lo : ∀ a b, 0 ≤ A a - A b - α b*(a-b)
  hi : ∀ a b, A a - A b - α b*(a-b) ≤ (a-b)^2/2

theorem hinge (a b : ℝ) : 0 ≤ (max a 0)^2/2 - (max b 0)^2/2 - max b 0*(a-b) ∧
    (max a 0)^2/2 - (max b 0)^2/2 - max b 0*(a-b) ≤ (a-b)^2/2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> constructor <;>
    nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

theorem profileZero : Profile (fun _ => 0) (fun _ => 0) :=
  ⟨fun a b => by simp, fun a b => by simp; positivity⟩

theorem profileSquare : Profile (fun x => x^2/2) (fun x => x) :=
  ⟨fun a b => by nlinarith [sq_nonneg (a-b)], fun a b => by nlinarith [sq_nonneg (a-b)]⟩

theorem profileHinge {ε : ℝ} (hε : ε^2 = 1) (c : ℝ) :
    Profile (fun x => (max (ε*x-c) 0)^2/2) (fun x => ε*max (ε*x-c) 0) := by
  constructor <;> intro a b <;> obtain ⟨h1, h2⟩ := hinge (ε*a-c) (ε*b-c)
  · linarith
  · have : (ε*a-c-(ε*b-c))^2 = (a-b)^2 := by linear_combination (a-b)^2*hε
    linarith

theorem Profile.compl {A α : ℝ → ℝ} (h : Profile A α) :
    Profile (fun x => x^2/2 - A x) (fun x => x - α x) := by
  constructor <;> intro a b
  · linarith [h.hi a b]
  · linarith [h.lo a b]

/-- Coordinate of `z - xs` along `p`. -/
noncomputable def coord (xs p z : E) : ℝ := ⟪z-xs,p⟫/⟪p,p⟫

/-- A family of functions that are separable in the coordinates along `p`, `r` and the rest. -/
noncomputable def model (μ L v σ : ℝ) (xs p r : E) (A B : ℝ → ℝ) (z : E) : ℝ :=
  v + μ/2*⟪z-xs,z-xs⟫ + (L-μ)*(⟪p,p⟫*A (coord xs p z) + ⟪r,r⟫*B (coord xs r z) +
    σ/2*(⟪z-xs,z-xs⟫ - ⟪p,p⟫*(coord xs p z)^2 - ⟪r,r⟫*(coord xs r z)^2))

noncomputable def modelGrad (μ L σ : ℝ) (xs p r : E) (α β : ℝ → ℝ) (z : E) : E :=
  μ • (z-xs) + (L-μ) • (α (coord xs p z) • p + β (coord xs r z) • r +
    σ • (z - xs - coord xs p z • p - coord xs r z • r))

theorem coord_mul {xs p : E} (hp : p ≠ 0) (z : E) : ⟪z-xs,p⟫ = ⟪p,p⟫*coord xs p z := by
  have : ⟪p,p⟫ ≠ 0 := fun h => hp (inner_self_eq_zero.mp h)
  unfold coord; field_simp

theorem coord_eval {xs p r : E} (hp : p ≠ 0) (hr : r ≠ 0) (hpr : ⟪p,r⟫ = 0) (s t : ℝ) :
    coord xs p (xs + s • p + t • r) = s ∧ coord xs r (xs + s • p + t • r) = t := by
  have h1 : ⟪p,p⟫ ≠ 0 := fun h => hp (inner_self_eq_zero.mp h)
  have h2 : ⟪r,r⟫ ≠ 0 := fun h => hr (inner_self_eq_zero.mp h)
  have e : xs + s • p + t • r - xs = s • p + t • r := by abel
  unfold coord
  rw [e]
  simp only [inner_add_left, real_inner_smul_left]
  rw [real_inner_comm p r, hpr]
  constructor <;> field_simp <;> ring

theorem model_between {v σ : ℝ} {xs p r : E} {A α B β : ℝ → ℝ} (hL : μ < L)
    (hp : p ≠ 0) (hr : r ≠ 0) (hpr : ⟪p,r⟫ = 0) (hA : Profile A α) (hB : Profile B β)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Between (model μ L v σ xs p r A B) (modelGrad μ L σ xs p r α β) μ L := by
  have main : ∀ a b : E, ∃ dA dB w u : ℝ, 0 ≤ dA ∧ 0 ≤ dB ∧ 0 ≤ w ∧ u = ⟪a-b,a-b⟫ ∧
      dA + dB + w ≤ u/2 ∧
      model μ L v σ xs p r A B a = model μ L v σ xs p r A B b +
        ⟪modelGrad μ L σ xs p r α β b, a-b⟫ + μ/2*u + (L-μ)*(dA + dB + σ*w) := by
    intro a b
    have pa := coord_mul (xs := xs) hp a
    have pb := coord_mul (xs := xs) hp b
    have ra := coord_mul (xs := xs) hr a
    have rb := coord_mul (xs := xs) hr b
    have hU : a - b = (a-xs) - (b-xs) := by abel
    have hP : 0 ≤ ⟪p,p⟫ := real_inner_self_nonneg
    have hR : 0 ≤ ⟪r,r⟫ := real_inner_self_nonneg
    unfold model modelGrad
    rw [hU]
    generalize coord xs p a = sa at *
    generalize coord xs p b = sb at *
    generalize coord xs r a = ta at *
    generalize coord xs r b = tb at *
    generalize a - xs = x at *
    generalize b - xs = y at *
    have hw : 0 ≤ ⟪(x-y) - (sa-sb) • p - (ta-tb) • r, (x-y) - (sa-sb) • p - (ta-tb) • r⟫ :=
      real_inner_self_nonneg
    have ew : ⟪(x-y) - (sa-sb) • p - (ta-tb) • r, (x-y) - (sa-sb) • p - (ta-tb) • r⟫ =
        ⟪x-y,x-y⟫ - ⟪p,p⟫*(sa-sb)^2 - ⟪r,r⟫*(ta-tb)^2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm x p, real_inner_comm y p, real_inner_comm x r, real_inner_comm y r,
        real_inner_comm p r, hpr, pa, pb, ra, rb]
      ring
    rw [ew] at hw
    have dA := mul_nonneg hP (hA.lo sa sb)
    have dA' := mul_le_mul_of_nonneg_left (hA.hi sa sb) hP
    have dB := mul_nonneg hR (hB.lo ta tb)
    have dB' := mul_le_mul_of_nonneg_left (hB.hi ta tb) hR
    refine ⟨_, _, _, _, dA, dB, div_nonneg hw (by norm_num : (0:ℝ) ≤ 2), rfl, ?_, ?_⟩
    · linarith
    · simp only [inner_sub_left, inner_sub_right, inner_add_left,
        real_inner_smul_left]
      rw [real_inner_comm x p, real_inner_comm y p, real_inner_comm x r, real_inner_comm y r,
        real_inner_comm x y, pa, pb, ra, rb]
      ring
  constructor <;> intro a b <;>
    obtain ⟨dA, dB, w, u, a0, b0, w0, hu, hsum, e⟩ := main a b <;> rw [e, ← hu]
  · have := mul_nonneg (sub_pos.mpr hL).le (add_nonneg (add_nonneg a0 b0) (mul_nonneg h0 w0))
    linarith
  · have h2 : dA + dB + σ*w ≤ u/2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hL).le
    linarith

/-- Every member of the family that is standard on the rectangle has a sharp first step. -/
theorem model_sharp {v σ : ℝ} {xs p r : E} {A α B β : ℝ → ℝ} (hμ : 0 < μ) (hL : μ < L)
    (hp : p ≠ 0) (hpr : ⟪p,r⟫ = 0) (hlen : μ*‖p‖ = L*‖r‖)
    (hA : Profile A α) (hB : Profile B β) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (α0 : α 0 = 0) (β0 : β 0 = 0) (A0 : ∀ s, 0 ≤ s → s ≤ 1 → A s = 0)
    (B0 : ∀ t, -((L-μ)/(L+μ)) ≤ t → t ≤ 1 → B t = t^2/2) :
    SharpStep (model μ L v σ xs p r A B) (modelGrad μ L σ xs p r α β) μ L
      xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) ∧ model μ L v σ xs p r A B xs = v := by
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at hlen
    exact hp (norm_eq_zero.mp ((mul_eq_zero.mp hlen).resolve_left hμ.ne'))
  have hq : 0 < (L-μ)/(L+μ) := div_pos (sub_pos.mpr hL) (by linarith)
  have hb := model_between (μ := μ) (v := v) (xs := xs) hL hp hr hpr hA hB h0 h1
  have ev : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
      model μ L v σ xs p r A B (xs + s • p + t • r) =
        v + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 := by
    intro s t a b c d
    obtain ⟨e1, e2⟩ := coord_eval (xs := xs) hp hr hpr s t
    have e : xs + s • p + t • r - xs = s • p + t • r := by abel
    unfold model
    rw [e1, e2, A0 s a b, B0 t c d, e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p r, hpr, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have at0 : model μ L v σ xs p r A B xs = v := by
    have := ev 0 0 le_rfl zero_le_one (by linarith) zero_le_one
    simpa using this
  have g0 : modelGrad μ L σ xs p r α β xs = 0 := by
    simp [modelGrad, coord, α0, β0]
  have best : ∀ z, model μ L v σ xs p r A B xs ≤ model μ L v σ xs p r A B z := by
    intro z
    have := hb.low z xs
    rw [g0, inner_zero_left, add_zero] at this
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hμ).le real_inner_self_nonneg)) this
  refine ⟨(sufficient hμ hL (ofBetween hb hμ hL) best hp hpr hlen ?_).1, at0⟩
  intro s t a b c d
  rw [at0]; exact ev s t a b c d

/-- At every point off the rectangle two admissible functions with the same sharp step differ. -/
theorem flexible (hμ : 0 < μ) (hL : μ < L) {xs p r : E} (hp : p ≠ 0) (hpr : ⟪p,r⟫ = 0)
    (hlen : μ*‖p‖ = L*‖r‖) (v : ℝ) (z : E)
    (hz : ¬ ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ -((L-μ)/(L+μ)) ≤ t ∧ t ≤ 1 ∧ z = xs + s • p + t • r) :
    ∃ (f₁ f₂ : E → ℝ) (g₁ g₂ : E → E),
      SharpStep f₁ g₁ μ L xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) ∧ f₁ xs = v ∧
      SharpStep f₂ g₂ μ L xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) ∧ f₂ xs = v ∧
      f₁ z ≠ f₂ z := by
  have hr : r ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hlen
    exact hp (norm_eq_zero.mp ((mul_eq_zero.mp hlen).resolve_left hμ.ne'))
  have hd : 0 < L-μ := sub_pos.mpr hL
  have hq : 0 < (L-μ)/(L+μ) := div_pos hd (by linarith)
  have hP : 0 < ⟪p,p⟫ := lt_of_le_of_ne real_inner_self_nonneg (fun h => hp (inner_self_eq_zero.mp h.symm))
  have hR : 0 < ⟪r,r⟫ := lt_of_le_of_ne real_inner_self_nonneg (fun h => hr (inner_self_eq_zero.mp h.symm))
  obtain ⟨b1, b2⟩ := model_sharp (v := v) (xs := xs) hμ hL hp hpr hlen profileZero profileSquare
    le_rfl zero_le_one rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  by_cases hw : z - xs - coord xs p z • p - coord xs r z • r = 0
  · have hz' : z = xs + coord xs p z • p + coord xs r z • r := by
      have h := sub_eq_zero.mp hw
      rw [← h]; abel
    by_contra none
    -- a changed profile along `p`, then one along `r`
    have viaP : ∀ ε c : ℝ, ε^2 = 1 → 0 ≤ c → (∀ s, 0 ≤ s → s ≤ 1 → ε*s-c ≤ 0) →
        0 < ε*coord xs p z - c → False := by
      intro ε c hε hc hin hout
      obtain ⟨c1, c2⟩ := model_sharp (v := v) (xs := xs) hμ hL hp hpr hlen (profileHinge hε c)
        profileSquare le_rfl zero_le_one (by simp [hc]) rfl
        (fun s a b => by simp [max_eq_right (hin s a b)]) (fun _ _ _ => rfl)
      refine none ⟨_, _, _, _, b1, b2, c1, c2, ?_⟩
      intro e
      unfold model at e; beta_reduce at e
      rw [max_eq_left hout.le] at e
      have := mul_pos hd (mul_pos hP (pow_pos hout 2))
      linarith
    have viaR : ∀ ε c : ℝ, ε^2 = 1 → 0 ≤ c → (∀ t, -((L-μ)/(L+μ)) ≤ t → t ≤ 1 → ε*t-c ≤ 0) →
        0 < ε*coord xs r z - c → False := by
      intro ε c hε hc hin hout
      obtain ⟨c1, c2⟩ := model_sharp (v := v) (xs := xs) hμ hL hp hpr hlen profileZero
        (profileHinge hε c).compl le_rfl zero_le_one rfl (by simp [hc])
        (fun _ _ _ => rfl) (fun s a b => by simp [max_eq_right (hin s a b)])
      refine none ⟨_, _, _, _, b1, b2, c1, c2, ?_⟩
      intro e
      unfold model at e; beta_reduce at e
      rw [max_eq_left hout.le] at e
      have := mul_pos hd (mul_pos hR (pow_pos hout 2))
      linarith
    by_cases h1 : 0 ≤ coord xs p z
    · by_cases h2 : coord xs p z ≤ 1
      · by_cases h3 : -((L-μ)/(L+μ)) ≤ coord xs r z
        · by_cases h4 : coord xs r z ≤ 1
          · exact absurd ⟨_, _, h1, h2, h3, h4, hz'⟩ hz
          · exact viaR 1 1 (by norm_num) zero_le_one (fun t _ b => by linarith) (by linarith)
        · exact viaR (-1) ((L-μ)/(L+μ)) (by norm_num) hq.le (fun t a _ => by linarith) (by linarith)
      · exact viaP 1 1 (by norm_num) zero_le_one (fun t _ b => by linarith) (by linarith)
    · exact viaP (-1) 0 (by norm_num) le_rfl (fun t a _ => by linarith) (by linarith)
  · obtain ⟨c1, c2⟩ := model_sharp (v := v) (xs := xs) hμ hL hp hpr hlen profileZero profileSquare
      zero_le_one le_rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    refine ⟨_, _, _, _, b1, b2, c1, c2, ?_⟩
    intro e
    have hpos : 0 < ⟪z - xs - coord xs p z • p - coord xs r z • r,
        z - xs - coord xs p z • p - coord xs r z • r⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (fun h => hw (inner_self_eq_zero.mp h.symm))
    have pz := coord_mul (xs := xs) hp z
    have rz := coord_mul (xs := xs) hr z
    unfold model at e; beta_reduce at e
    generalize coord xs p z = s at *
    generalize coord xs r z = t at *
    generalize z - xs = x at *
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hpos
    rw [real_inner_comm x p, real_inner_comm x r, real_inner_comm p r, hpr, pz, rz] at hpos
    have := mul_pos hd hpos
    linarith

/-- **The forced set.** Fix the data of a sharp step. The points at which all admissible functions
with this data agree are exactly the points of the rectangle. -/
theorem forcedSet (hμ : 0 < μ) (hL : μ < L) {xs x₀ x₁ : E} (h : SharpStep f g μ L xs x₀ x₁) (z : E) :
    let q := (L-μ)/(L+μ)
    (∀ (f' : E → ℝ) (g' : E → E), SharpStep f' g' μ L xs x₀ x₁ → f' xs = f xs → f' z = f z) ↔
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ -q ≤ t ∧ t ≤ 1 ∧
      z = xs + s • axisP q (x₀-xs) (x₁-xs) + t • axisR q (x₀-xs) (x₁-xs) := by
  intro q
  obtain ⟨e0, e1, hp, hpr, hlen, hval⟩ := forced hμ hL h
  constructor
  · intro all
    by_contra hz
    obtain ⟨f₁, f₂, g₁, g₂, s1, v1, s2, v2, ne⟩ := flexible hμ hL hp hpr hlen (f xs) z hz
    rw [← e0, ← e1] at s1 s2
    exact ne ((all f₁ g₁ s1 v1).trans (all f₂ g₂ s2 v2).symm)
  · rintro ⟨s, t, a, b, c, d, rfl⟩ f' g' h' hv
    obtain ⟨_, _, _, _, _, hval'⟩ := forced hμ hL h'
    rw [(hval s t a b c d).1, (hval' s t a b c d).1, hv]

/-- Sharp steps exist whenever the space has two orthogonal directions. -/
theorem attained (hμ : 0 < μ) (hL : μ < L) {xs p r : E} (hp : p ≠ 0) (hpr : ⟪p,r⟫ = 0)
    (hlen : μ*‖p‖ = L*‖r‖) : ∃ (f : E → ℝ) (g : E → E),
      SharpStep f g μ L xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) :=
  ⟨_, _, (model_sharp (v := 0) hμ hL hp hpr hlen profileZero profileSquare
    le_rfl zero_le_one rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1⟩

/-- The two axes in the characterisation are unique, and so is the next iterate. -/
theorem axesUnique (hμ : 0 < μ) (hL : μ < L) (hf : InClass f g μ L) {xs x₀ x₁ p r : E}
    (best : ∀ z, f xs ≤ f z) (hx : g x₀ ≠ 0) (st : ExactStep f g x₀ x₁) (h1 : x₀ = xs + p + r)
    (h2 : ⟪p,r⟫ = 0) (h3 : μ*‖p‖ = L*‖r‖)
    (h4 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2) :
    x₁ = xs + ((L-μ)/(L+μ)) • (p - r) ∧ p = axisP ((L-μ)/(L+μ)) (x₀-xs) (x₁-xs) ∧
      r = axisR ((L-μ)/(L+μ)) (x₀-xs) (x₁-xs) := by
  have hq : (L-μ)/(L+μ) ≠ 0 := (div_pos (sub_pos.mpr hL) (by linarith)).ne'
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at h3
    have hr := norm_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_left (hμ.trans hL).ne')
    apply hx
    rw [h1, hz, hr, add_zero, add_zero]
    exact gradZero (between hf hμ) (hμ.trans hL) best
  subst h1
  have h5 := (sufficient hμ hL hf best hp h2 h3 h4).2 x₁ st
  generalize (L-μ)/(L+μ) = q at *
  have e0 : xs + p + r - xs = p + r := by abel
  have e1 : q⁻¹ • (x₁ - xs) = p - r := by
    rw [h5, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]
  refine ⟨h5, ?_, ?_⟩
  · unfold axisP; rw [e0, e1]; module
  · unfold axisR; rw [e0, e1]; module

/-- In dimension one no step is sharp. -/
theorem notOnLine (hμ : 0 < μ) (hL : μ < L) (f : ℝ → ℝ) (g : ℝ → ℝ) (xs x₀ x₁ : ℝ) :
    ¬ SharpStep f g μ L xs x₀ x₁ := by
  intro h
  obtain ⟨_, _, hp, hpr, hlen, _⟩ := forced hμ hL h
  have key : ∀ p r : ℝ, p ≠ 0 → ⟪p,r⟫ = 0 → μ*‖p‖ = L*‖r‖ → False := by
    intro p r hp hpr hlen
    have h0 : p*r = 0 := by simpa [mul_comm] using hpr
    have hr := (mul_eq_zero.mp h0).resolve_left hp
    rw [hr, norm_zero, mul_zero] at hlen
    exact hp (norm_eq_zero.mp ((mul_eq_zero.mp hlen).resolve_left hμ.ne'))
  exact key _ _ hp hpr hlen

/-- The bound for `N ≥ 1` steps is attained exactly when the first step is sharp. -/
theorem manySteps (hμ : 0 < μ) (hL : μ < L) (hf : InClass f g μ L) (X : ℕ → E) {xs : E}
    (best : ∀ z, f xs ≤ f z) (hx : g (X 0) ≠ 0) (steps : ∀ k, ExactStep f g (X k) (X (k+1)))
    (N : ℕ) (hN : 1 ≤ N) :
    f (X N) - f xs = ((L-μ)/(L+μ))^(2*N)*(f (X 0) - f xs) ↔
    f (X 1) - f xs = ((L-μ)/(L+μ))^2*(f (X 0) - f xs) := by
  have hq : 0 < (L-μ)/(L+μ) := div_pos (sub_pos.mpr hL) (by linarith)
  constructor
  · intro e
    have b1 := bound hμ hL hf best (steps 0)
    have chain : ∀ n, f (X (n+1)) - f xs ≤ ((L-μ)/(L+μ))^(2*n)*(f (X 1) - f xs) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have b2 := bound hμ hL hf best (steps (n+1))
        have := mul_le_mul_of_nonneg_left ih (pow_pos hq 2).le
        calc _ ≤ _ := b2
          _ ≤ _ := this
          _ = _ := by ring
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    apply le_antisymm b1
    have h2 := chain n
    rw [e] at h2
    apply le_of_mul_le_mul_left _ (pow_pos hq (2*n))
    calc _ = _ := by ring
      _ ≤ _ := h2
  · intro e
    exact (forever hμ hL X ⟨hf, best, hx, steps 0, e⟩ steps N).2.2

end Class
end OAMD.LineSearch
