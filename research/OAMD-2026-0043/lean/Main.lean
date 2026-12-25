import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-norm Parseval frames under burst erasures

Part 1 (namespace `OAMD.Burst`) is the frequency estimate for sums of `L` consecutive terms of
a periodic sequence. It is copied from the note OAMD-2026-0009.
Part 2 (namespace `OAMD.BurstGap`) proves the strict bound, the explicit gap and the bound by
the planar optimum. A frame is a function `v : ℕ → EuclideanSpace ℝ (Fin d)` with period `n`.
-/

section Planar
open Real Set
namespace OAMD.Burst

theorem cot_order : StrictAntiOn (fun x : ℝ => x * cos x / sin x) (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact (continuous_id.mul (differentiable_cos.continuous)).continuousOn.div (differentiable_sin.continuous).continuousOn
      fun x hx => (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  intro x hx
  obtain ⟨hp,hl⟩ := interior_subset hx
  have hs := sin_pos_of_pos_of_lt_pi hp hl
  have hd := ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) hs.ne'
  refine lt_of_eq_of_lt hd.deriv ?_
  apply div_neg_of_neg_of_pos _ (by positivity)
  simp only [Pi.mul_apply]
  have dec : StrictAntiOn (fun t : ℝ => sin t * cos t - t) (Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (((differentiable_sin.continuous).mul (differentiable_cos.continuous)).sub continuous_id).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have hp' := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hl)
    refine lt_of_eq_of_lt (((hasDerivAt_sin t).mul (hasDerivAt_cos t)).sub (hasDerivAt_id' t)).deriv ?_
    nlinarith [sin_sq_add_cos_sq t]
  have h := dec ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp
  simp only [sin_zero,zero_mul,sub_zero] at h
  nlinarith [congrArg (fun z : ℝ => x*z) (sin_sq_add_cos_sq x)]

theorem first_lobe (r : ℝ) (hr : 2 ≤ r) :
    StrictAntiOn (fun x : ℝ => sin (r*x) / sin x) (Ioo 0 (π/r)) := by
  have pr : 0 < r := by linarith
  have bound : ∀ x ∈ Ioo 0 (π/r), x < π := by
    intro x hx
    have : x*r < π := (lt_div_iff₀ pr).mp hx.2
    nlinarith [hx.1]
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact ((differentiable_sin.continuous).comp (continuous_const.mul continuous_id)).continuousOn.div
      (differentiable_sin.continuous).continuousOn fun x hx => (sin_pos_of_pos_of_lt_pi hx.1 (bound x hx)).ne'
  intro x hx
  have h : x ∈ Ioo 0 (π/r) := interior_subset hx
  have hp := h.1
  have hl := bound x h
  have ht : r*x < π := by rw [mul_comm]; exact (lt_div_iff₀ pr).mp h.2
  have hs := sin_pos_of_pos_of_lt_pi hp hl
  have hp' : 0 < r*x := by positivity
  have hs' := sin_pos_of_pos_of_lt_pi hp' ht
  have cmp := cot_order ⟨hp,hl⟩ ⟨hp',ht⟩ (by nlinarith : x < r*x)
  have cmp' := (div_lt_div_iff₀ hs' hs).mp cmp
  have hd := ((hasDerivAt_id' x).const_mul r).sin.div (hasDerivAt_sin x) hs.ne'
  refine lt_of_eq_of_lt hd.deriv ?_
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith

theorem premium (r a : ℝ) (hr : 2 ≤ r) (ha : 0 < a) (h : r*a ≤ π/2) :
    1/r < sin a / sin (r*a) := by
  have pr : 0 < r := by linarith
  have ss := sin_pos_of_pos_of_lt_pi (show 0 < r*a by positivity) (by linarith [pi_pos])
  have mono : StrictAntiOn (fun x : ℝ => sin (r*x) - r*sin x) (Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (((differentiable_sin.continuous).comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (differentiable_sin.continuous))).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hx0 := hx.1
    have cx := cos_lt_cos_of_nonneg_of_le_pi hx0.le
      (show r*x ≤ π by nlinarith [hx.2,pi_pos]) (show x < r*x by nlinarith)
    have hd := ((hasDerivAt_id' x).const_mul r).sin.sub ((hasDerivAt_sin x).const_mul r)
    refine lt_of_eq_of_lt hd.deriv ?_
    nlinarith
  have h' := mono ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha
  simp only [mul_zero,sin_zero,sub_zero] at h'
  rw [div_lt_div_iff₀ pr ss]
  linarith

theorem envelope (r a x : ℝ) (hr : 2 ≤ r) (ha : 0 < a) (h : r*a ≤ π/2)
    (hax : a < x) (hx : x ≤ π/2) :
    |sin (r*x)| / sin x < sin (r*a) / sin a := by
  have pr : 0 < r := by linarith
  have px := ha.trans hax
  have sa : a < π/r := (lt_div_iff₀ pr).mpr (by linarith [pi_pos])
  have sx := sin_pos_of_pos_of_lt_pi px (by linarith [pi_pos])
  by_cases hlow : x < π/r
  · have p := sin_pos_of_pos_of_lt_pi (show 0 < r*x by positivity)
      (by linarith [(lt_div_iff₀ pr).mp hlow])
    rw [abs_of_pos p]
    exact first_lobe r hr ⟨ha,sa⟩ ⟨px,hlow⟩ hax
  let b := π/2/r
  have pb : 0 < b := by unfold b; positivity
  have be : b*r = π/2 := div_mul_cancel₀ _ pr.ne'
  have hb : b < π/r := (lt_div_iff₀ pr).mpr (by linarith [pi_pos])
  have ab : a ≤ b := (le_div_iff₀ pr).mpr (by linarith)
  have bx := hb.trans_le (le_of_not_gt hlow)
  have sb := sin_pos_of_pos_of_lt_pi pb (by linarith [pi_pos])
  have cmp := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ b) hx bx
  calc
    _ ≤ 1 / sin x := div_le_div_of_nonneg_right (abs_sin_le_one _) sx.le
    _ < 1 / sin b := one_div_lt_one_div_of_lt sb cmp
    _ = sin (r*b) / sin b := by rw [mul_comm r b,be,sin_pi_div_two]
    _ ≤ _ := (first_lobe r hr).antitoneOn ⟨ha,sa⟩ ⟨pb,hb⟩ ab

theorem mesh (n r t : ℝ) (hr : 2 ≤ r) (hn : 2*r ≤ n) (ht : 1 < t) (htn : 2*t ≤ n) :
    |sin (r*(t*π/n))| / sin (t*π/n) < sin (r*(π/n)) / sin (π/n) := by
  have pn : 0 < n := by linarith
  apply envelope r _ _ hr (by positivity)
  · rw [← mul_div_assoc,div_le_iff₀ pn]
    nlinarith [mul_le_mul_of_nonneg_right hn pi_pos.le]
  · exact (div_lt_div_iff_of_pos_right pn).mpr (by nlinarith [pi_pos])
  · rw [div_le_iff₀ pn]
    nlinarith [mul_le_mul_of_nonneg_right htn pi_pos.le]

theorem sharp (r a x : ℝ) (hr : 2 ≤ r) (ha : 0 < a) (h : r*a ≤ π/2)
    (hax : a ≤ x) (hx : x ≤ π/2) :
    |sin (r*x)| / sin x ≤ sin (r*a) / sin a ∧
    (|sin (r*x)| / sin x = sin (r*a) / sin a ↔ x = a) := by
  rcases hax.eq_or_lt with he|hl
  · subst x
    have pr : 0 < r := by linarith
    have sp := sin_pos_of_pos_of_lt_pi (show 0 < r*a by positivity) (by linarith [pi_pos])
    simp [abs_of_pos sp]
  have hlt := envelope r a x hr ha h hl hx
  exact ⟨hlt.le,iff_of_false hlt.ne hl.ne'⟩

theorem reciprocal (n r t : ℝ) (hr : 2 ≤ r) (hn : 2*r ≤ n)
    (ht : 1 ≤ t) (htn : 2*t ≤ n) (hs : sin (r*(t*π/n)) ≠ 0) :
    1/r < sin (π/n) / sin (r*(π/n)) ∧
    sin (π/n) / sin (r*(π/n)) ≤ sin (t*π/n) / |sin (r*(t*π/n))| ∧
    (sin (π/n) / sin (r*(π/n)) = sin (t*π/n) / |sin (r*(t*π/n))| ↔ t=1) := by
  have pn : 0 < n := by linarith
  have pr : 0 < r := by linarith
  have pa : 0 < π/n := by positivity
  have ha : r*(π/n) ≤ π/2 := by
    rw [← mul_div_assoc,div_le_iff₀ pn]
    nlinarith [mul_le_mul_of_nonneg_right hn pi_pos.le]
  refine ⟨premium r _ hr pa ha, ?_⟩
  have sa := sin_pos_of_pos_of_lt_pi (show 0 < r*(π/n) by positivity) (by linarith [pi_pos])
  rcases ht.eq_or_lt with he|hl
  · subst t
    simp [abs_of_pos sa]
  have ht' : 0 < t := by linarith
  have st := sin_pos_of_pos_of_lt_pi (show 0 < t*π/n by positivity)
    (by rw [div_lt_iff₀ pn]; nlinarith [pi_pos])
  have lo := sin_pos_of_pos_of_lt_pi pa (by nlinarith [pi_pos])
  have hcmp := (div_lt_div_iff₀ st lo).mp (mesh n r t hr hn hl htn)
  have bound : sin (π/n) / sin (r*(π/n)) < sin (t*π/n) / |sin (r*(t*π/n))| := by
    rw [div_lt_div_iff₀ sa (abs_pos.mpr hs)]
    linarith
  exact ⟨bound.le,iff_of_false bound.ne hl.ne'⟩

def Signed (n u v : ℕ) : Prop := (u : ZMod n) = v ∨ (u : ZMod n) = -(v : ZMod n)

variable {n u v w : ℕ}

theorem signed_symm (h : Signed n u v) : Signed n v u := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem signed_trans (h : Signed n u v) (k : Signed n v w) : Signed n u w := by
  unfold Signed at *
  rcases h with h|h <;> rcases k with k|k <;> simp [h,k]

theorem signed_mul (h : Signed n u v) (c : ℕ) : Signed n (c*u) (c*v) := by
  unfold Signed at *
  rcases h with h|h <;> simp [Nat.cast_mul,h]

theorem flip (hu : u ≤ n) : (↑(n-u) : ZMod n) = -(u : ZMod n) := by
  rw [Nat.cast_sub hu,ZMod.natCast_self,zero_sub]

theorem fold (hn : 0 < n) (hu : (u : ZMod n) ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*t ≤ n ∧ Signed n u t := by
  let : NeZero n := ⟨hn.ne'⟩
  let a := (u : ZMod n).val
  have hlt : a < n := ZMod.val_lt _
  have hcast : (a : ZMod n) = u := ZMod.natCast_zmod_val _
  have ha : a ≠ 0 := fun h => hu (by rw [← hcast,h,Nat.cast_zero])
  by_cases h : 2*a ≤ n
  · exact ⟨a,by omega,h,Or.inl hcast.symm⟩
  exact ⟨n-a,by omega,by omega,Or.inr (by rw [flip hlt.le,neg_neg,hcast])⟩

theorem canonical (ul : u < n) (hv : 0 < v) (vl : v < n) :
    Signed n u v ↔ u=v ∨ u=n-v := by
  have eq (x : ℕ) (hx : x < n) : ((u : ZMod n) = x) ↔ u=x := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ul,Nat.mod_eq_of_lt hx]
  unfold Signed
  rw [← flip vl.le, eq v vl, eq (n-v) (by omega)]

theorem short_inverse (L : ℕ) (lo : 1 < L) (hi : L+1 < n) (hc : L.Coprime n) :
    ∃ r : ℕ, 2 ≤ r ∧ 2*r ≤ n ∧ Signed n (r*L) 1 := by
  have hn : 1 < n := by omega
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn⟩
  let a := ((L : ZMod n)⁻¹).val
  have he : (↑a : ZMod n) * L = 1 := by
    unfold a
    rw [ZMod.natCast_zmod_val,mul_comm,ZMod.coe_mul_inv_eq_one L hc]
  have ha : (a : ZMod n) ≠ 0 := fun h => by rw [h,zero_mul] at he; exact zero_ne_one he
  obtain ⟨r,hr,hb,hs⟩ := fold (by omega : 0 < n) ha
  have hin : Signed n (r*L) 1 := by
    have aux := signed_mul (signed_symm hs) L
    rw [Nat.mul_comm L r,Nat.mul_comm L a] at aux
    exact signed_trans aux (Or.inl (by rw [Nat.cast_mul,he,Nat.cast_one]))
  have hne : r ≠ 1 := by
    intro h
    rw [h,one_mul] at hin
    have := (canonical (by omega : L < n) (by omega : 0 < 1) hn).mp hin
    omega
  exact ⟨r,by omega,hb,hin⟩

noncomputable def mag (n u : ℕ) := |sin ((u:ℝ)*π/n)|

theorem period_mag (hn : 0 < n) (h : (u : ZMod n) = v) : mag n u = mag n v := by
  obtain ⟨z,hz⟩ := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).dvd
  have hz' : (v:ℝ) - u = (n:ℝ)*z := by exact_mod_cast hz
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : (v:ℝ)*π/n = (u:ℝ)*π/n + (z:ℝ)*π := by
    field_simp
    linarith [congrArg (fun a : ℝ => a*π) hz']
  unfold mag
  rw [eq,sin_add_int_mul_pi,abs_mul,abs_zpow]
  simp

theorem signed_mag (hn : 0 < n) (h : Signed n u v) : mag n u = mag n v := by
  rcases h with h|h
  · exact period_mag hn h
  have he : (↑(u+v) : ZMod n) = ↑(0:ℕ) := by rw [Nat.cast_add,h,neg_add_cancel,Nat.cast_zero]
  obtain ⟨z,hz⟩ := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).dvd
  have hz' : (0:ℝ) - (u+v:ℕ) = (n:ℝ)*z := by exact_mod_cast hz
  push_cast at hz'
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : (v:ℝ)*π/n = -((u:ℝ)*π/n) - (z:ℝ)*π := by
    field_simp
    linarith [congrArg (fun a : ℝ => a*π) hz']
  unfold mag
  rw [eq,sin_sub_int_mul_pi,sin_neg,abs_mul,abs_zpow]
  simp

theorem mag_pos (hu : 0 < u) (hl : u < n) :
    0 < sin ((u:ℝ)*π/n) := by
  have pu : 0 < (u:ℝ) := by exact_mod_cast hu
  have pl : (u:ℝ) < n := by exact_mod_cast hl
  have pn := pu.trans pl
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ pn]
  nlinarith [pi_pos]

noncomputable def wave (n m : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2*((m:ℝ)*π/n) : ℝ) : ℂ))

theorem chord (n m k : ℕ) : ‖wave n m ^ k - 1‖ = 2 * mag n (k*m) := by
  unfold wave
  rw [← Complex.exp_natCast_mul]
  have eq : (k:ℂ) * (Complex.I * ((2*((m:ℝ)*π/n) : ℝ) : ℂ)) =
      Complex.I * ((2*(((k*m:ℕ):ℝ)*π/n) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem gain (L : ℕ) (hu : 0 < u) (hl : u < n) :
    ‖∑ j ∈ Finset.range L, wave n u ^ j‖ = mag n (L*u) / mag n u := by
  have he := chord n u 1
  rw [pow_one,one_mul] at he
  have hp : 0 < mag n u := abs_pos.mpr (mag_pos hu hl).ne'
  have hne : wave n u ≠ 1 := by
    intro h
    rw [h,sub_self,norm_zero] at he
    linarith
  rw [geom_sum_eq hne,norm_div,chord,he,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {r L m : ℕ}

theorem index_pair (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1)
    (hm : 0 < m) (ml : m < n) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*t ≤ n ∧ Signed n (L*m) t ∧ Signed n (r*t) m ∧
      (t=1 ↔ m=r ∨ m=n-r) := by
  have back := signed_mul hi m
  rw [show m*(r*L)=r*(L*m) by ring, mul_one] at back
  have nz : ((L*m:ℕ) : ZMod n) ≠ 0 := by
    intro h
    have hz : (m : ZMod n) = ↑(0:ℕ) := by
      have hs := signed_symm back
      unfold Signed at hs
      rw [show (↑(r*(L*m)):ZMod n) = 0 by rw [Nat.cast_mul,h,mul_zero]] at hs
      simpa using hs
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ml,Nat.zero_mod] at hz
    omega
  obtain ⟨t,ht,htn,hs⟩ := fold (by omega : 0 < n) nz
  have hrm := signed_trans (signed_mul (signed_symm hs) r) back
  refine ⟨t,ht,htn,hs,hrm,?_⟩
  rw [← canonical ml (by omega : 0 < r) (by omega : r < n)]
  constructor
  · intro he
    rw [he,mul_one] at hrm
    exact signed_symm hrm
  intro h
  have ht1 := signed_trans (signed_symm hs) (signed_mul h L)
  rw [Nat.mul_comm L r] at ht1
  have one := (canonical (by omega : t < n) (by omega : 0 < 1) (by omega : 1 < n)).mp
    (signed_trans ht1 hi)
  omega

theorem spectral (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1)
    (hm : 0 < m) (ml : m < n) :
    1/(r:ℝ) < sin (π/n) / sin (r*(π/n)) ∧
    sin (π/n) / sin (r*(π/n)) ≤ ‖∑ j ∈ Finset.range L, wave n m ^ j‖ ∧
    (sin (π/n) / sin (r*(π/n)) = ‖∑ j ∈ Finset.range L, wave n m ^ j‖ ↔
      m=r ∨ m=n-r) := by
  obtain ⟨t,ht,htn,hf,hg,he⟩ := index_pair hr hb hi hm ml
  have hn : 0 < n := by omega
  have hm' : 0 < mag n m := abs_pos.mpr (mag_pos hm ml).ne'
  have hmag : |sin ((r:ℝ)*(t*π/n))| = mag n m := by
    rw [← signed_mag hn hg]
    unfold mag
    rw [Nat.cast_mul]
    ring_nf
  have hz := abs_pos.mp (hmag.symm ▸ hm' : 0 < |sin ((r:ℝ)*(t*π/n))|)
  have result := reciprocal n r t (by exact_mod_cast hr) (by exact_mod_cast hb)
    (by exact_mod_cast ht) (by exact_mod_cast htn) hz
  rw [hmag,show (t:ℝ)=1 ↔ t=1 by simp,he] at result
  have hft : mag n (L*m) = sin ((t:ℝ)*π/n) := by
    rw [signed_mag hn hf,mag,abs_of_pos (mag_pos ht (by omega : t < n))]
  rw [gain L hm ml,hft]
  exact result

theorem least_gain (n L : ℕ) (lo : 1 < L) (hi : L+1 < n) (hc : L.Coprime n) :
    ∃ r : ℕ, 2 ≤ r ∧ 2*r ≤ n ∧ Signed n (r*L) 1 ∧
    ∀ m : ℕ, 0 < m → m < n →
      1/(r:ℝ) < sin (π/n) / sin (r*(π/n)) ∧
      sin (π/n) / sin (r*(π/n)) ≤ ‖∑ j ∈ Finset.range L, wave n m ^ j‖ ∧
      (sin (π/n) / sin (r*(π/n)) = ‖∑ j ∈ Finset.range L, wave n m ^ j‖ ↔
        m=r ∨ m=n-r) := by
  obtain ⟨r,hr,hb,hs⟩ := short_inverse L lo hi hc
  exact ⟨r,hr,hb,hs,fun _ hm ml => spectral hr hb hs hm ml⟩

open Finset ComplexConjugate
noncomputable def coef (n : ℕ) (z : ℕ → ℂ) (m : ℕ) :=
  ∑ j ∈ range n, wave n m ^ j * z j
noncomputable def blockSum (L : ℕ) (z : ℕ → ℂ) (j : ℕ) :=
  ∑ k ∈ range L, z (j+k)
noncomputable def mass (n : ℕ) (z : ℕ → ℂ) :=
  ∑ j ∈ range n, ‖z j‖^2
noncomputable def rho (n r : ℕ) := sin (π/n) / sin (r*(π/n))

theorem modulus (n m : ℕ) : ‖wave n m‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem turn (n m : ℕ) : wave n m ^ n = 1 := by
  have h := chord n m n
  have z : (↑(n*m) : ZMod n) = ↑(0:ℕ) := by simp
  by_cases hn : 0 < n
  · rw [period_mag hn z] at h
    simpa [mag,sub_eq_zero] using h
  · have : n=0 := by omega
    simp [this]

theorem rotate {z : ℕ → ℂ} (hz : ∀ j, z (j+n) = z j) (k : ℕ) :
    (∑ j ∈ range n, z (j+k)) = ∑ j ∈ range n, z j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := sum_range_succ (fun j => z (j+k)) n
    have b := sum_range_succ' (fun j => z (j+k)) n
    simp only [Nat.zero_add, show n+k=k+n by omega, hz] at a b
    rw [ih] at a
    simp only [show ∀ j, j + k.succ = j+1+k by intros; omega]
    exact add_right_cancel (b.symm.trans a)

theorem sum_wave (hm : 0 < m) (ml : m < n) :
    (∑ j ∈ range n, wave n m ^ j) = 0 := by
  have ho := chord n m 1
  rw [pow_one,one_mul] at ho
  have hp : 0 < mag n m := abs_pos.mpr (mag_pos hm ml).ne'
  have ne : wave n m ≠ 1 := by
    intro h
    rw [h,sub_self,norm_zero] at ho
    linarith
  rw [geom_sum_eq ne,turn,sub_self,zero_div]

theorem exchange (n m j : ℕ) : wave n m ^ j = wave n j ^ m := by
  unfold wave
  rw [← Complex.exp_natCast_mul,← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem neutral (n m j : ℕ) : wave n m ^ j * conj (wave n m ^ j) = 1 := by
  rw [Complex.mul_conj',norm_pow,modulus]
  simp

theorem orthogonal (hi : u < n) (hj : v < n) :
    (∑ m ∈ range n, wave n m ^ u * conj (wave n m ^ v)) = if u=v then (n:ℂ) else 0 := by
  by_cases h : u=v
  · subst u
    simp only [neutral,ite_true,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne h with huv|hvu
  · calc
      _ = conj (∑ m ∈ range n, wave n (v-u) ^ m) := by
        rw [map_sum]
        apply sum_congr rfl
        intro m _
        rw [exchange n (v-u) m,show v=u+(v-u) by omega,pow_add,map_mul,← mul_assoc,neutral,one_mul]
        simp
      _ = 0 := by rw [sum_wave (by omega) (by omega),map_zero]
  · calc
      _ = ∑ m ∈ range n, wave n (u-v) ^ m := by
        apply sum_congr rfl
        intro m _
        rw [exchange n (u-v) m,show u=(u-v)+v by omega,pow_add,mul_assoc,neutral,mul_one]
        simp
      _ = 0 := sum_wave (by omega) (by omega)


theorem inverse_coef (z : ℕ → ℂ) (hv : v < n) :
    (∑ m ∈ range n, coef n z m * conj (wave n m ^ v)) = (n:ℂ) * z v := by
  simp only [coef,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range n, (if j=v then (n:ℂ) else 0) * z j := by
      refine sum_congr rfl ?_
      intro j hj
      rw [← orthogonal (mem_range.mp hj) hv,sum_mul]
      apply sum_congr rfl
      intro m _
      ring
    _ = _ := by simp [ite_mul, hv]

theorem parseval (n : ℕ) (z : ℕ → ℂ) : mass n (coef n z) = n * mass n z := by
  have h : (∑ m ∈ range n, coef n z m * conj (coef n z m)) =
      (n:ℂ) * ∑ j ∈ range n, z j * conj (z j) := by
    calc
      _ = ∑ m ∈ range n, ∑ j ∈ range n,
          coef n z m * conj (wave n m ^ j) * conj (z j) := by
        apply sum_congr rfl
        intro m _
        change coef n z m * conj (∑ j ∈ range n, wave n m ^ j * z j) = _
        rw [map_sum,mul_sum]
        simp only [map_mul,mul_assoc]
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl ?_
        intro j hj
        rw [← sum_mul,inverse_coef z (mem_range.mp hj),mul_assoc]
  apply Complex.ofReal_injective
  simpa only [mass,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.mul_conj'] using h

theorem shift_coef {z : ℕ → ℂ} (hz : ∀ j, z (j+n) = z j) (m k : ℕ) :
    coef n (fun j => z (j+k)) m = conj (wave n m ^ k) * coef n z m := by
  have hp : ∀ j, wave n m ^ (j+n) * z (j+n) = wave n m ^ j * z j := by
    intro j
    rw [pow_add,turn,mul_one,hz]
  have rot := rotate (z:=fun j => wave n m ^ j * z j) hp k
  unfold coef
  rw [← rot,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [pow_add]
  conv_lhs => rw [← one_mul (wave n m ^ j),← neutral n m k]
  ring

theorem block_coef {z : ℕ → ℂ} (hz : ∀ j, z (j+n) = z j) (m L : ℕ) :
    coef n (blockSum L z) m = conj (∑ k ∈ range L, wave n m ^ k) * coef n z m := by
  conv_lhs => simp only [coef,blockSum,mul_sum]
  rw [sum_comm,map_sum,sum_mul]
  exact sum_congr rfl fun k _ => shift_coef hz m k


variable {z : ℕ → ℂ}

theorem pointwise (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1)
    (hz : ∀ j, z (j+n) = z j) (zero : ∑ j ∈ range n, z j = 0)
    (ml : m < n) :
    rho n r ^ 2 * ‖coef n z m‖^2 ≤ ‖coef n (blockSum L z) m‖^2 ∧
    (rho n r ^ 2 * ‖coef n z m‖^2 = ‖coef n (blockSum L z) m‖^2 ↔
      m=r ∨ m=n-r ∨ coef n z m = 0) := by
  rw [block_coef hz,norm_mul,mul_pow,RCLike.norm_conj]
  by_cases h : coef n z m = 0
  · simp [h]
  have hm : 0 < m := by
    by_contra! h0
    have : m=0 := by omega
    apply h
    simp [coef,wave,this,zero]
  obtain ⟨hp,hbnd,he⟩ := spectral hr hb hi hm ml
  have hp' : 0 < rho n r := lt_trans (by positivity) hp
  have pos : 0 < ‖coef n z m‖^2 := pow_pos (norm_pos_iff.mpr h) _
  refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le hbnd _) pos.le, ?_⟩
  rw [mul_left_inj' pos.ne',sq_eq_sq₀ hp'.le (norm_nonneg _)]
  simp only [rho,he,h,or_false]

theorem energy (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1)
    (hz : ∀ j, z (j+n) = z j) (zero : ∑ j ∈ range n, z j = 0) :
    rho n r ^ 2 * mass n z ≤ mass n (blockSum L z) ∧
    (rho n r ^ 2 * mass n z = mass n (blockSum L z) ↔
      ∀ m < n, m=r ∨ m=n-r ∨ coef n z m = 0) := by
  have hn : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have upper := fun m (hm : m ∈ range n) => (pointwise hr hb hi hz zero (mem_range.mp hm)).1
  rw [← mul_le_mul_iff_right₀ pn, ← mul_right_inj' pn.ne',mul_left_comm (n:ℝ),
    ← parseval,← parseval]
  unfold mass
  rw [mul_sum]
  refine ⟨sum_le_sum upper, ?_⟩
  constructor
  · intro H m hm
    apply (pointwise hr hb hi hz zero hm).2.mp
    by_contra h
    have strict := sum_lt_sum upper ⟨m,mem_range.mpr hm,
      lt_of_le_of_ne (upper m (mem_range.mpr hm)) h⟩
    exact strict.ne H
  intro H
  exact sum_congr rfl fun m hm =>
    (pointwise hr hb hi hz zero (mem_range.mp hm)).2.mpr (H m (mem_range.mp hm))

end OAMD.Burst
end Planar

open Finset
namespace OAMD.BurstGap

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem rotate_sum {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, f (i+n) = f i) (j : ℕ) :
    ∑ i ∈ range n, f (j+i) = ∑ i ∈ range n, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := sum_range_succ (fun i => f (j+i)) n
    have b := sum_range_succ' (fun i => f (j+i)) n
    simp only [hf, add_zero] at a b
    rw [← ih]
    have e : ∑ i ∈ range n, f (j+1+i) = ∑ i ∈ range n, f (j+(i+1)) :=
      sum_congr rfl fun i _ => by rw [show j+1+i = j+(i+1) by omega]
    linarith

theorem pack_sum (f : ℕ → ℝ) (k L : ℕ) :
    ∑ m ∈ range k, ∑ i ∈ range L, f (m*L+i) = ∑ i ∈ range (k*L), f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem cs_of_nonneg {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2*t*b + t*t*c) : b^2 ≤ a*c := by
  have := discrim_le_zero (a:=c) (b:=2*b) (c:=a) (fun t => by linarith [h t])
  unfold discrim at this
  nlinarith

variable {d : ℕ}

/-- The quadratic form of `E - W_i`, polarised. -/
noncomputable def slack (v : ℕ → Vec d) (E : ℝ) (L i : ℕ) (x y : Vec d) : ℝ :=
  E * ⟪x, y⟫ - ∑ j ∈ range L, ⟪v (i+j), x⟫ * ⟪v (i+j), y⟫

noncomputable def slackVec (v : ℕ → Vec d) (E : ℝ) (L i : ℕ) (z : Vec d) : Vec d :=
  E • z - ∑ j ∈ range L, ⟪v (i+j), z⟫ • v (i+j)

noncomputable def ax (a : Fin d) : Vec d := EuclideanSpace.single a 1

theorem ax_inner (a : Fin d) (x : Vec d) : ⟪ax a, x⟫ = x a := by
  simp [ax, EuclideanSpace.inner_single_left]

theorem inner_ax (a : Fin d) (x : Vec d) : ⟪x, ax a⟫ = x a := by
  rw [real_inner_comm, ax_inner]

theorem ax_ax (a b : Fin d) : ⟪(ax a : Vec d), ax b⟫ = if a = b then 1 else 0 := by
  rw [ax_inner]; simp [ax]

theorem ax_val (a b : Fin d) : (ax b : Vec d) a = if a = b then 1 else 0 := by
  rw [← ax_inner, ax_ax]

theorem norm_sq_sum (x : Vec d) : ‖x‖^2 = ∑ a, (x a)^2 := EuclideanSpace.real_norm_sq_eq x

variable {v : ℕ → Vec d} {E : ℝ} {L : ℕ}

theorem slackVec_inner (i : ℕ) (x z : Vec d) :
    ⟪x, slackVec v E L i z⟫ = slack v E L i x z := by
  unfold slackVec slack
  rw [inner_sub_right, real_inner_smul_right, inner_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_comm x, mul_comm]

theorem slack_cs (cap : ∀ i x, 0 ≤ slack v E L i x x) (i : ℕ) (x y : Vec d) :
    slack v E L i x y ^ 2 ≤ slack v E L i x x * slack v E L i y y := by
  apply cs_of_nonneg
  intro t
  have h := cap i (x + t • y)
  have e : slack v E L i (x + t • y) (x + t • y) =
      slack v E L i x x + 2*t*slack v E L i x y + t*t*slack v E L i y y := by
    unfold slack
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x y]
    have : ∑ j ∈ range L, (⟪v (i+j), x⟫ + t*⟪v (i+j), y⟫) * (⟪v (i+j), x⟫ + t*⟪v (i+j), y⟫) =
        ∑ j ∈ range L, ⟪v (i+j), x⟫ * ⟪v (i+j), x⟫ + 2*t*∑ j ∈ range L, ⟪v (i+j), x⟫ * ⟪v (i+j), y⟫
          + t*t*∑ j ∈ range L, ⟪v (i+j), y⟫ * ⟪v (i+j), y⟫ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this]; ring
  linarith

/-- The trace of a slack. -/
theorem slack_trace {c : ℝ} (hc : ∀ i, ‖v i‖^2 = c) (i : ℕ) :
    ∑ a, slack v E L i (ax a) (ax a) = d*E - L*c := by
  unfold slack
  have e : ∀ a : Fin d, ⟪(ax a : Vec d), ax a⟫ = 1 := fun a => by rw [ax_ax, ite_eq_left rfl]
  simp only [e, mul_one, inner_ax]
  rw [sum_sub_distrib, sum_comm]
  simp only [← pow_two, ← norm_sq_sum, hc]
  simp

/-- The contraction: `|T z|^2 ≤ (tr T) <z, T z>`. -/
theorem slack_contract {c : ℝ} (hc : ∀ i, ‖v i‖^2 = c)
    (cap : ∀ i x, 0 ≤ slack v E L i x x) (i : ℕ) (z : Vec d) :
    ‖slackVec v E L i z‖^2 ≤ (d*E - L*c) * slack v E L i z z := by
  rw [norm_sq_sum, ← slack_trace (E:=E) (L:=L) hc i, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [← ax_inner, slackVec_inner]
  exact slack_cs cap i _ _

theorem slide_vec (i : ℕ) (z : Vec d) :
    slackVec v E L i z + ⟪v i, z⟫ • v i =
      slackVec v E L (i+1) z + ⟪v (i+L), z⟫ • v (i+L) := by
  have a := sum_range_succ (fun j => ⟪v (i+j), z⟫ • v (i+j)) L
  have b := sum_range_succ' (fun j => ⟪v (i+j), z⟫ • v (i+j)) L
  have e : ∑ j ∈ range L, ⟪v (i+1+j), z⟫ • v (i+1+j) = ∑ j ∈ range L, ⟪v (i+(j+1)), z⟫ • v (i+(j+1)) :=
    sum_congr rfl fun j _ => by rw [show i+1+j = i+(j+1) by omega]
  unfold slackVec
  rw [e]
  rw [a, add_zero] at b
  have b' : ∑ j ∈ range L, ⟪v (i+(j+1)), z⟫ • v (i+(j+1)) =
      ∑ j ∈ range L, ⟪v (i+j), z⟫ • v (i+j) + ⟪v (i+L), z⟫ • v (i+L) - ⟪v i, z⟫ • v i := by
    rw [b]; abel
  rw [b']; abel

theorem slide_form (i : ℕ) (z : Vec d) :
    slack v E L i z z + ⟪v i, z⟫^2 = slack v E L (i+1) z z + ⟪v (i+L), z⟫^2 := by
  have h := congrArg (fun w => ⟪z, w⟫) (slide_vec (v:=v) (E:=E) (L:=L) i z)
  simp only [inner_add_right, slackVec_inner, real_inner_smul_right] at h
  rw [real_inner_comm (v i) z, real_inner_comm (v (i+L)) z] at h
  nlinarith [h]

/-- One step of length `L` can enlarge a small inner product only by a bounded factor. -/
theorem one_step {c r : ℝ} (cpos : 0 < c) (r0 : 0 ≤ r) (r1 : r < 1) (hr : d*E - L*c = c*r^2)
    (hc : ∀ i, ‖v i‖^2 = c) (cap : ∀ i x, 0 ≤ slack v E L i x x) (i : ℕ) (z : Vec d) :
    |⟪v (i+L), z⟫| ≤ (1/(1-r)) * (|⟪v i, z⟫| + 2*√(slack v E L (i+1) z z)) := by
  set s := slack v E L i z z
  set s' := slack v E L (i+1) z z
  set x := |⟪v i, z⟫|
  set x' := |⟪v (i+L), z⟫|
  have x0 : 0 ≤ x := abs_nonneg _
  have x0' : 0 ≤ x' := abs_nonneg _
  have hs : 0 ≤ s := cap i z
  have hs' : 0 ≤ s' := cap (i+1) z
  have nv : ∀ i, ‖v i‖ = √c := fun i => by rw [← hc i, Real.sqrt_sq (norm_nonneg _)]
  have ctr : ∀ i, ‖slackVec v E L i z‖ ≤ √c * r * √(slack v E L i z z) := by
    intro i
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt cpos.le, Real.sq_sqrt (cap i z), ← hr]
    exact slack_contract hc cap i z
  have tri : √c * x' ≤ √c * x + √c * r * √s + √c * r * √s' := by
    have h := slide_vec (v:=v) (E:=E) (L:=L) i z
    have e : ⟪v (i+L), z⟫ • v (i+L) =
        slackVec v E L i z + ⟪v i, z⟫ • v i - slackVec v E L (i+1) z := by rw [h]; abel
    have h1 : ‖⟪v (i+L), z⟫ • v (i+L)‖ = √c * x' := by rw [norm_smul, nv, mul_comm]; rfl
    have h2 : ‖⟪v i, z⟫ • v i‖ = √c * x := by rw [norm_smul, nv, mul_comm]; rfl
    rw [← h1, ← h2, e]
    have t1 := norm_sub_le (slackVec v E L i z + ⟪v i, z⟫ • v i) (slackVec v E L (i+1) z)
    have t2 := norm_add_le (slackVec v E L i z) (⟪v i, z⟫ • v i)
    linarith [ctr i, ctr (i+1)]
  have sc : 0 < √c := Real.sqrt_pos.mpr cpos
  have tri' : x' ≤ x + r*√s + r*√s' := by
    have : √c * x' ≤ √c * (x + r*√s + r*√s') := by linarith
    exact le_of_mul_le_mul_left this sc
  have root : √s ≤ √s' + x' := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := slide_form (v:=v) (E:=E) (L:=L) i z
    have h1 : x'^2 = ⟪v (i+L), z⟫^2 := sq_abs _
    have h3 : √s'^2 = s' := Real.sq_sqrt hs'
    nlinarith [sq_nonneg (⟪v i, z⟫), mul_nonneg (Real.sqrt_nonneg s') x0']
  have p : 0 < 1 - r := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ p]
  nlinarith [mul_le_mul_of_nonneg_left root r0, Real.sqrt_nonneg s', mul_nonneg r0 (Real.sqrt_nonneg s')]

/-- `k` disjoint windows leave out `b` neighbours. -/
theorem packing {k b : ℕ} (per : ∀ i, v (i+(k*L+b)) = v i)
    (tight : ∀ x, ∑ i ∈ range (k*L+b), ⟪v i, x⟫^2 = ‖x‖^2) (j : ℕ) (z : Vec d) :
    ∑ m ∈ range k, slack v E L (j+b+m*L) z z =
      (k*E-1)*‖z‖^2 + ∑ a ∈ range b, ⟪v (j+a), z⟫^2 := by
  have h := rotate_sum (n:=k*L+b) (f:=fun i => ⟪v i, z⟫^2) (fun i => by rw [per]) j
  rw [tight, add_comm (k*L) b, sum_range_add, ← pack_sum] at h
  unfold slack
  rw [sum_sub_distrib]
  have e : ∑ m ∈ range k, ∑ i ∈ range L, ⟪v (j+b+m*L+i), z⟫ * ⟪v (j+b+m*L+i), z⟫ =
      ∑ m ∈ range k, ∑ i ∈ range L, ⟪v (j+(b+(m*L+i))), z⟫^2 :=
    sum_congr rfl fun m _ => sum_congr rfl fun i _ => by
      rw [pow_two, show j+b+m*L+i = j+(b+(m*L+i)) by omega]
  rw [e, real_inner_self_eq_norm_sq]
  simp only [sum_const, card_range, nsmul_eq_mul]
  linarith

theorem norm_count {n : ℕ} {c : ℝ} (hc : ∀ i, ‖v i‖^2 = c)
    (tight : ∀ x, ∑ i ∈ range n, ⟪v i, x⟫^2 = ‖x‖^2) : (n:ℝ)*c = d := by
  have h : ∑ a : Fin d, ∑ i ∈ range n, ⟪v i, ax a⟫^2 = ∑ a : Fin d, (1:ℝ) :=
    sum_congr rfl fun a _ => by
      rw [tight, ← real_inner_self_eq_norm_sq, ax_ax, ite_eq_left rfl]
  rw [sum_comm] at h
  simp only [inner_ax, ← norm_sq_sum, hc] at h
  simpa using h

theorem exists_normal {b : ℕ} (hbd : b < d) (v : ℕ → Vec d) :
    ∃ z : Vec d, z ≠ 0 ∧ ∀ a < b, ⟪v a, z⟫ = 0 := by
  let f : Vec d →ₗ[ℝ] (Fin b → ℝ) := LinearMap.pi fun a => (innerₛₗ ℝ (v a))
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hbd
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨z, h0, fun a ha => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hz) ⟨a, ha⟩

/-- Growth of the part of the frame seen by one fixed vector, over `k` steps of length `L`. -/
theorem chain {k b : ℕ} {c r : ℝ} (hb : 0 < b) (cpos : 0 < c) (r0 : 0 ≤ r) (r1 : r < 1)
    (hr : d*E - L*c = c*r^2) (hc : ∀ i, ‖v i‖^2 = c)
    (cap : ∀ i x, 0 ≤ slack v E L i x x)
    (per : ∀ i, v (i+(k*L+b)) = v i)
    (tight : ∀ x, ∑ i ∈ range (k*L+b), ⟪v i, x⟫^2 = ‖x‖^2) (j : ℕ) (z : Vec d)
    (hE : 0 ≤ k*E-1) :
    (k*E-1)*‖z‖^2 + ∑ a ∈ range b, ⟪v (j+(k*L+b-1)+a), z⟫^2 ≤
      (1+((2*k+1)*(1/(1-r))^k)^2) * ((k*E-1)*‖z‖^2 + ∑ a ∈ range b, ⟪v (j+a), z⟫^2) := by
  set Q := (k*E-1)*‖z‖^2 + ∑ a ∈ range b, ⟪v (j+a), z⟫^2 with hQ
  set R := 1/(1-r) with hR
  have q0 : 0 ≤ ∑ a ∈ range b, ⟪v (j+a), z⟫^2 := sum_nonneg fun _ _ => sq_nonneg _
  have e0 : 0 ≤ (k*E-1)*‖z‖^2 := mul_nonneg hE (sq_nonneg _)
  have Q0 : 0 ≤ Q := add_nonneg e0 q0
  have R1 : 1 ≤ R := by rw [hR, le_div_iff₀ (by linarith)]; linarith
  have small : ∀ m < k, √(slack v E L (j+b+m*L) z z) ≤ √Q := by
    intro m hm
    apply Real.sqrt_le_sqrt
    rw [hQ, ← packing (E:=E) per tight j z]
    exact single_le_sum (f:=fun m => slack v E L (j+b+m*L) z z)
      (fun i _ => cap _ _) (mem_range.mpr hm)
  have grow : ∀ m ≤ k, |⟪v (j+(b-1)+m*L), z⟫| ≤ (2*m+1)*R^m*√Q := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one, one_mul, zero_mul, add_zero]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      have : ⟪v (j+(b-1)), z⟫^2 ≤ ∑ a ∈ range b, ⟪v (j+a), z⟫^2 :=
        single_le_sum (f:=fun a => ⟪v (j+a), z⟫^2) (s:=range b)
          (fun i _ => sq_nonneg _) (mem_range.mpr (by omega : b-1 < b))
      linarith
    | succ m ih =>
      intro hm
      have h := one_step cpos r0 r1 hr hc cap (j+(b-1)+m*L) z
      rw [show j+(b-1)+m*L+1 = j+b+m*L by omega,
        show j+(b-1)+m*L+L = j+(b-1)+(m+1)*L by rw [Nat.succ_mul]; omega] at h
      have h1 := ih (by omega)
      have h2 := small m (by omega)
      have Rm : 1 ≤ R^m := one_le_pow₀ R1
      have sQ := Real.sqrt_nonneg Q
      calc _ ≤ R * (|⟪v (j+(b-1)+m*L), z⟫| + 2*√(slack v E L (j+b+m*L) z z)) := h
        _ ≤ R * ((2*m+1)*R^m*√Q + 2*(R^m*√Q)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : √Q ≤ R^m*√Q := le_mul_of_one_le_left sQ Rm
          linarith
        _ = _ := by push_cast; ring
  have last := grow k le_rfl
  have sq : ⟪v (j+(k*L+b-1)), z⟫^2 ≤ ((2*k+1)*R^k)^2*Q := by
    rw [show j+(k*L+b-1) = j+(b-1)+k*L by omega, ← sq_abs]
    calc _ ≤ ((2*k+1)*R^k*√Q)^2 := pow_le_pow_left₀ (abs_nonneg _) last 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt Q0]
  have split : ∑ a ∈ range b, ⟪v (j+(k*L+b-1)+a), z⟫^2 ≤
      ⟪v (j+(k*L+b-1)), z⟫^2 + ∑ a ∈ range b, ⟪v (j+a), z⟫^2 := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
    rw [sum_range_succ', add_comm]
    have e : ∑ a ∈ range b', ⟪v (j+(k*L+(b'+1)-1)+(a+1)), z⟫^2 = ∑ a ∈ range b', ⟪v (j+a), z⟫^2 :=
      sum_congr rfl fun a _ => by
        rw [show j+(k*L+(b'+1)-1)+(a+1) = j+a+(k*L+(b'+1)) by omega, per]
    rw [e, sum_range_succ, add_zero]
    linarith [sq_nonneg ⟪v (j+b'), z⟫]
  calc _ ≤ ((2*k+1)*R^k)^2*Q + Q := by linarith
    _ = _ := by ring

/-- A cap `E` on every burst forces `k E - 1` to be bounded below. -/
theorem gap_of_cap {k b : ℕ} (hb : 0 < b) (hbd : b < d)
    (per : ∀ i, v (i+(k*L+b)) = v i) (eqn : ∀ i, ‖v i‖ = ‖v 0‖)
    (tight : ∀ x, ∑ i ∈ range (k*L+b), ⟪v i, x⟫^2 = ‖x‖^2)
    (cap : ∀ j x, ∑ i ∈ range L, ⟪v (j+i), x⟫^2 ≤ E*‖x‖^2)
    (small : ((k*L+b : ℕ):ℝ)*E - L < 1) :
    1 ≤ ((k*L+b : ℕ):ℝ) * (1+((2*k+1)*(1/(1-√(((k*L+b : ℕ):ℝ)*E-L)))^k)^2)^(k*L+b) * (k*E-1) := by
  set n := k*L+b with hn
  set c := ‖v 0‖^2 with hcdef
  have npos : 0 < n := by omega
  have hc : ∀ i, ‖v i‖^2 = c := fun i => by rw [eqn]
  have count := norm_count hc tight
  have nposR : (0:ℝ) < n := by exact_mod_cast npos
  have dpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have cpos : 0 < c := by
    by_contra! h
    nlinarith
  have cap' : ∀ i x, 0 ≤ slack v E L i x x := by
    intro i x
    unfold slack
    rw [real_inner_self_eq_norm_sq]
    simp only [← pow_two]
    linarith [cap i x]
  have tr0 : 0 ≤ d*E - L*c := by
    rw [← slack_trace hc 0]
    exact sum_nonneg fun a _ => cap' 0 _
  have fac : d*E - L*c = c*(n*E-L) := by rw [← count]; ring
  have t0 : 0 ≤ n*E-L := by
    rw [fac] at tr0
    exact nonneg_of_mul_nonneg_right tr0 cpos
  set r := √(n*E-L) with hrdef
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r1 : r < 1 := by rw [hrdef, Real.sqrt_lt' one_pos]; simpa using small
  have hr : d*E - L*c = c*r^2 := by rw [hrdef, Real.sq_sqrt t0, fac]
  obtain ⟨z, z0, hz⟩ := exists_normal hbd v
  have zp : 0 < ‖z‖^2 := by positivity
  have start : ∑ a ∈ range b, ⟪v (0+a), z⟫^2 = 0 :=
    sum_eq_zero fun a ha => by rw [zero_add, hz a (mem_range.mp ha)]; simp
  have hE : 0 ≤ k*E-1 := by
    have h := packing (E:=E) per tight 0 z
    rw [start, add_zero] at h
    have : 0 ≤ (k*E-1)*‖z‖^2 := by rw [← h]; exact sum_nonneg fun _ _ => cap' _ _
    exact nonneg_of_mul_nonneg_left this zp
  set G := 1+((2*k+1)*(1/(1-r))^k)^2 with hG
  have G1 : 1 ≤ G := by rw [hG]; linarith [sq_nonneg ((2*k+1)*(1/(1-r))^k)]
  have iter : ∀ m, (k*E-1)*‖z‖^2 + ∑ a ∈ range b, ⟪v (m*(n-1)+a), z⟫^2 ≤ G^m*((k*E-1)*‖z‖^2) := by
    intro m
    induction m with
    | zero => simpa using start.le
    | succ m ih =>
      have h := chain hb cpos r0 r1 hr hc cap' per tight (m*(n-1)) z hE
      rw [Nat.succ_mul, pow_succ' G m, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have each : ∀ i ∈ range n, ⟪v i, z⟫^2 ≤ G^n*((k*E-1)*‖z‖^2) := by
    intro i hi
    have hi := mem_range.mp hi
    have h := iter (n-i)
    have idx : v ((n-i)*(n-1)) = v i := by
      have step : ∀ q, v (i+q*n) = v i := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← add_assoc, per, ih]
      rw [← step (n-i-1)]
      congr 1
      obtain ⟨p, hp⟩ : ∃ p, n = i+p+1 := ⟨n-i-1, by omega⟩
      rw [hp, show i+p+1-i = p+1 by omega, show i+p+1-1 = i+p by omega, show p+1-1 = p by omega]
      ring
    have first := single_le_sum (f:=fun a => ⟪v ((n-i)*(n-1)+a), z⟫^2) (s:=range b)
      (fun i _ => sq_nonneg _) (mem_range.mpr hb)
    simp only [add_zero, idx] at first
    have mono : G^(n-i) ≤ G^n := pow_le_pow_right₀ G1 (by omega)
    have := mul_le_mul_of_nonneg_right mono (mul_nonneg hE zp.le)
    linarith [mul_nonneg hE zp.le]
  have total := sum_le_sum each
  rw [tight, sum_const, card_range, nsmul_eq_mul] at total
  have : 1*‖z‖^2 ≤ (n*G^n*(k*E-1))*‖z‖^2 := by linarith
  exact le_of_mul_le_mul_right this zp

/-- An explicit gap for every equal-norm Parseval frame. -/
theorem explicit_gap {k b : ℕ} (hb : 0 < b) (hbk : b < k) (hbd : b < d)
    (per : ∀ i, v (i+(k*L+b)) = v i) (eqn : ∀ i, ‖v i‖ = ‖v 0‖)
    (tight : ∀ x, ∑ i ∈ range (k*L+b), ⟪v i, x⟫^2 = ‖x‖^2)
    (cap : ∀ j x, ∑ i ∈ range L, ⟪v (j+i), x⟫^2 ≤ E*‖x‖^2) :
    1/(k:ℝ) + 1/((k:ℝ)*((k*L+b : ℕ):ℝ)*(1+(3*(k:ℝ))^(2*k+2))^(k*L+b)) ≤ E := by
  have main := gap_of_cap hb hbd per eqn tight cap
  have hcast : ((k*L+b : ℕ):ℝ) = k*L+b := by push_cast; rfl
  have npos : 0 < k*L+b := by omega
  have nR : (0:ℝ) < ((k*L+b : ℕ):ℝ) := by exact_mod_cast npos
  set n := k*L+b with hn
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have kp : (0:ℝ) < k := by linarith
  have bk : (b:ℝ)+1 ≤ k := by exact_mod_cast hbk
  set H := 1+(3*(k:ℝ))^(2*k+2) with hH
  have H4 : 4 ≤ H := by
    have h1 : 3*(k:ℝ) ≤ (3*(k:ℝ))^(2*k+2) := le_self_pow₀ (by linarith) (by omega)
    linarith
  have Hn : 4 ≤ H^n := H4.trans (le_self_pow₀ (by linarith) (by omega))
  have HnP : 0 < H^n := by linarith
  by_cases h : (n:ℝ)*E - L ≤ 1 - 3/(4*k)
  · have k3 : 0 < 3/(4*(k:ℝ)) := by positivity
    have main := main (by linarith)
    set r := √((n:ℝ)*E-L)
    have rb : r ≤ 1 - 3/(8*k) := by
      apply Real.sqrt_le_iff.mpr
      have e : 3/(4*(k:ℝ)) = 2*(3/(8*k)) := by field_simp; norm_num
      have s1 : 3/(8*(k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      refine ⟨by linarith, ?_⟩
      rw [e] at h
      nlinarith [sq_nonneg (3/(8*(k:ℝ)))]
    have gap : 3/(8*(k:ℝ)) ≤ 1 - r := by linarith
    have p1 : 0 < 3/(8*(k:ℝ)) := by positivity
    have Rb : 1/(1-r) ≤ 3*k := by
      calc _ ≤ 1/(3/(8*(k:ℝ))) := one_div_le_one_div_of_le p1 gap
        _ = 8*k/3 := by rw [one_div_div]
        _ ≤ 3*k := by linarith
    have R0 : 0 ≤ 1/(1-r) := by apply div_nonneg one_pos.le; linarith
    have Gb : 1+((2*k+1)*(1/(1-r))^k)^2 ≤ H := by
      have : (2*(k:ℝ)+1)*(1/(1-r))^k ≤ (3*k)*(3*k)^k :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ R0 Rb k) (by positivity) (by positivity)
      have t := pow_le_pow_left₀ (by positivity) this 2
      have e : ((3*(k:ℝ))*(3*k)^k)^2 = (3*k)^(2*k+2) := by ring
      rw [e] at t
      linarith
    have G0 : 0 < 1+((2*(k:ℝ)+1)*(1/(1-r))^k)^2 := by positivity
    have P := pow_le_pow_left₀ G0.le Gb n
    have f0 : 0 < (k:ℝ)*E-1 := by
      by_contra! hneg
      have : (n:ℝ) * (1+((2*k+1)*(1/(1-r))^k)^2)^n * (k*E-1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    have fin : 1 ≤ (n:ℝ)*H^n*(k*E-1) :=
      main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P nR.le) f0.le)
    have e : 1/(k:ℝ) + 1/((k:ℝ)*n*H^n) = (1 + 1/((n:ℝ)*H^n))/k := by field_simp
    rw [e, div_le_iff₀ kp]
    have : 1/((n:ℝ)*H^n) ≤ k*E-1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · push Not at h
    have a : 1/((k:ℝ)*n*H^n) ≤ 1/((k:ℝ)*n*4) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left Hn (by positivity))
    have e : 1/(k:ℝ) + 1/((k:ℝ)*n*4) = (n + 1/4)/(k*n) := by field_simp
    have goal : 1/(k:ℝ) + 1/((k:ℝ)*n*4) ≤ E := by
      rw [e, div_le_iff₀ (by positivity)]
      have h' : (1 - 3/(4*(k:ℝ)))*k < ((n:ℝ)*E-L)*k := mul_lt_mul_of_pos_right h kp
      have h2 : (1 - 3/(4*(k:ℝ)))*k = k - 3/4 := by field_simp
      rw [h2] at h'
      rw [hcast] at h' ⊢
      nlinarith
    linarith

/-- The strict inequality, as the existence of a bad burst and a bad signal. -/
theorem strict {k b : ℕ} (hb : 0 < b) (hbk : b < k) (hbd : b < d)
    (per : ∀ i, v (i+(k*L+b)) = v i) (eqn : ∀ i, ‖v i‖ = ‖v 0‖)
    (tight : ∀ x, ∑ i ∈ range (k*L+b), ⟪v i, x⟫^2 = ‖x‖^2) :
    ∃ j < k*L+b, ∃ x : Vec d, 1/(k:ℝ)*‖x‖^2 < ∑ i ∈ range L, ⟪v (j+i), x⟫^2 := by
  by_contra! bad
  have npos : 0 < k*L+b := by omega
  have cap : ∀ j x, ∑ i ∈ range L, ⟪v (j+i), x⟫^2 ≤ 1/(k:ℝ)*‖x‖^2 := by
    intro j x
    have step : ∀ q i, v (i+q*(k*L+b)) = v i := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => intro i; rw [Nat.succ_mul, ← add_assoc, per, ih]
    have h := bad (j%(k*L+b)) (Nat.mod_lt _ npos) x
    have e : ∀ i, v (j%(k*L+b)+i) = v (j+i) := by
      intro i
      rw [← step (j/(k*L+b)) (j%(k*L+b)+i)]
      congr 1
      have := Nat.div_add_mod' j (k*L+b)
      omega
    simpa only [e] using h
  have h := explicit_gap hb hbk hbd per eqn tight cap
  have : 0 < 1/((k:ℝ)*((k*L+b : ℕ):ℝ)*(1+(3*(k:ℝ))^(2*k+2))^(k*L+b)) := by
    have : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have : (0:ℝ) < ((k*L+b : ℕ):ℝ) := by exact_mod_cast npos
    positivity
  linarith

end OAMD.BurstGap

open Finset OAMD.Burst
namespace OAMD.BurstGap
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {d : ℕ} {v : ℕ → Vec d} {E : ℝ} {L : ℕ}

/-- Entry `(a,b)` of the outer product `v_j v_j^T` minus its average. -/
noncomputable def entry (v : ℕ → Vec d) (c : ℝ) (a b : Fin d) (j : ℕ) : ℝ :=
  v j a * v j b - if a = b then c/d else 0

theorem tight_entry {n : ℕ} (tight : ∀ x, ∑ i ∈ range n, ⟪v i, x⟫^2 = ‖x‖^2) (a b : Fin d) :
    ∑ i ∈ range n, v i a * v i b = if a = b then 1 else 0 := by
  have h := tight (ax a + ax b)
  have ha := tight (ax a)
  have hb := tight (ax b)
  rw [← real_inner_self_eq_norm_sq] at h ha hb
  simp only [inner_add_right, inner_add_left, inner_ax, ax_val, ite_true] at h ha hb
  have e : ∑ i ∈ range n, (v i a + v i b)^2 =
      ∑ i ∈ range n, (v i a)^2 + 2*∑ i ∈ range n, v i a * v i b + ∑ i ∈ range n, (v i b)^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ha, hb] at h
  have s : (if b = a then (1:ℝ) else 0) = if a = b then 1 else 0 := by simp [eq_comm]
  rw [s] at h
  linarith

theorem double_sq (x : Fin d → ℝ) (p : ℝ) :
    ∑ a, ∑ b, (x a * x b - if a = b then p else 0)^2 =
      (∑ a, (x a)^2)^2 - 2*p*(∑ a, (x a)^2) + d*p^2 := by
  have e : ∀ a b, (x a * x b - if a = b then p else 0)^2 =
      (x a)^2*(x b)^2 - (if a = b then 2*p*(x a)^2 - p^2 else 0) := by
    intro a b
    split_ifs with h
    · subst h; ring
    · ring
  have t : ∑ a, (2*p*(x a)^2 - p^2) = 2*p*(∑ a, (x a)^2) - d*p^2 := by
    rw [sum_sub_distrib, ← mul_sum]; simp
  simp only [e, sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← sum_sub_distrib, t, ← sum_mul_sum]
  ring

/-- In every dimension the worst error is at least the planar optimum. -/
theorem dimension_free {n r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) (hb : 2*r ≤ n)
    (hi : Signed n (r*L) 1) (per : ∀ i, v (i+n) = v i) (eqn : ∀ i, ‖v i‖ = ‖v 0‖)
    (tight : ∀ x, ∑ i ∈ range n, ⟪v i, x⟫^2 = ‖x‖^2)
    (cap : ∀ j x, ∑ i ∈ range L, ⟪v (j+i), x⟫^2 ≤ E*‖x‖^2) :
    ((L:ℝ) + rho n r)/n ≤ E := by
  set c := ‖v 0‖^2
  have hc : ∀ i, ‖v i‖^2 = c := fun i => by rw [eqn]
  have count := norm_count hc tight
  have nR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have dR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have cpos : 0 < c := by by_contra! h; nlinarith
  have cap' : ∀ i x, 0 ≤ slack v E L i x x := by
    intro i x
    unfold slack
    rw [real_inner_self_eq_norm_sq]
    simp only [← pow_two]
    linarith [cap i x]
  set σ := d*E - L*c with hσ
  have tr0 : 0 ≤ σ := by
    rw [hσ, ← slack_trace hc 0]
    exact sum_nonneg fun a _ => cap' 0 _
  -- scalar energy bound for every entry
  have ent : ∀ a b : Fin d, rho n r^2 * ∑ j ∈ range n, (entry v c a b j)^2 ≤
      ∑ j ∈ range n, (∑ i ∈ range L, entry v c a b (j+i))^2 := by
    intro a b
    have h := (energy (z:=fun j => (entry v c a b j : ℂ)) hr hb hi
      (fun j => by unfold entry; rw [per]) (by
        rw [← Complex.ofReal_sum]
        unfold entry
        rw [sum_sub_distrib, tight_entry tight]
        simp only [sum_const, card_range, nsmul_eq_mul]
        split_ifs
        · rw [← mul_div_assoc, count, div_self dp.ne']; simp
        · simp)).1
    simpa only [mass, blockSum, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      using h
  have lhs : ∑ a, ∑ b, ∑ j ∈ range n, (entry v c a b j)^2 = n*(c^2*(1-1/d)) := by
    have : ∀ j, ∑ a, ∑ b, (entry v c a b j)^2 = c^2*(1-1/d) := by
      intro j
      unfold entry
      rw [double_sq, ← norm_sq_sum, hc]
      field_simp; ring
    calc _ = ∑ j ∈ range n, ∑ a, ∑ b, (entry v c a b j)^2 := by
          exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm
      _ = _ := by simp [this]
  have rhs : ∀ j, ∑ a, ∑ b, (∑ i ∈ range L, entry v c a b (j+i))^2 ≤ σ^2*(1-1/d) := by
    intro j
    have conn : ∀ a b, ∑ i ∈ range L, entry v c a b (j+i) =
        (if a = b then σ/d else 0) - slack v E L j (ax a) (ax b) := by
      intro a b
      unfold entry slack
      rw [sum_sub_distrib]
      rw [ax_ax]
      simp only [inner_ax, sum_const, card_range, nsmul_eq_mul]
      by_cases h : a = b
      · simp only [h, ite_true, hσ]; field_simp; ring
      · simp only [h, ite_false]; ring
    have tr := slack_trace (E:=E) (L:=L) hc j
    have fro : ∑ a, ∑ b, slack v E L j (ax a) (ax b)^2 ≤ σ^2 := by
      calc _ ≤ ∑ a, ∑ b, slack v E L j (ax a) (ax a) * slack v E L j (ax b) (ax b) :=
            sum_le_sum fun a _ => sum_le_sum fun b _ => slack_cs cap' j _ _
        _ = σ^2 := by rw [← sum_mul_sum, tr, pow_two]
    have ex : ∑ a, ∑ b, (∑ i ∈ range L, entry v c a b (j+i))^2 =
        ∑ a, ∑ b, slack v E L j (ax a) (ax b)^2 - σ^2/d := by
      have e : ∀ a b, (∑ i ∈ range L, entry v c a b (j+i))^2 = slack v E L j (ax a) (ax b)^2 -
          (if a = b then 2*(σ/d)*slack v E L j (ax a) (ax b) - (σ/d)^2 else 0) := by
        intro a b
        rw [conn]
        split_ifs <;> ring
      have t : ∑ a, (2*(σ/d)*slack v E L j (ax a) (ax a) - (σ/d)^2) = σ^2/d := by
        rw [sum_sub_distrib, ← mul_sum, tr, ← hσ]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
      simp only [e, sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← sum_sub_distrib, t]
    rw [ex]
    have : σ^2*(1-1/d) = σ^2 - σ^2/d := by ring
    linarith
  have total : rho n r^2 * (n*(c^2*(1-1/d))) ≤ n*(σ^2*(1-1/d)) := by
    rw [← lhs, mul_sum]
    calc _ ≤ ∑ a, ∑ b, ∑ j ∈ range n, (∑ i ∈ range L, entry v c a b (j+i))^2 := by
          refine sum_le_sum fun a _ => ?_
          rw [mul_sum]
          exact sum_le_sum fun b _ => ent a b
      _ = ∑ j ∈ range n, ∑ a, ∑ b, (∑ i ∈ range L, entry v c a b (j+i))^2 :=
          (sum_congr rfl fun a _ => sum_comm).trans sum_comm
      _ ≤ ∑ j ∈ range n, σ^2*(1-1/d) := sum_le_sum fun j _ => rhs j
      _ = _ := by simp
  have q : 0 < 1-1/(d:ℝ) := by
    have : 1/(d:ℝ) ≤ 1/2 := one_div_le_one_div_of_le two_pos dR
    linarith
  have sqs : (rho n r*c)^2 ≤ σ^2 := by
    have : (n*(1-1/(d:ℝ)))*(rho n r*c)^2 ≤ (n*(1-1/(d:ℝ)))*σ^2 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have key : rho n r*c ≤ σ := le_of_sq_le_sq sqs tr0
  rw [div_le_iff₀ nR]
  have : (rho n r + L)*c ≤ (E*n)*c := by
    rw [show (E*n)*c = E*(n*c) by ring, count]; linarith
  linarith [le_of_mul_le_mul_right this cpos]

/-- One extra vector (`n = k L + 1`), any dimension: a closed-form gap. -/
theorem one_extra {k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (hL : 2 ≤ L)
    (per : ∀ i, v (i+(k*L+1)) = v i) (eqn : ∀ i, ‖v i‖ = ‖v 0‖)
    (tight : ∀ x, ∑ i ∈ range (k*L+1), ⟪v i, x⟫^2 = ‖x‖^2)
    (cap : ∀ j x, ∑ i ∈ range L, ⟪v (j+i), x⟫^2 ≤ E*‖x‖^2) :
    ((L:ℝ) + Real.sin (Real.pi/((k*L+1 : ℕ):ℝ)) /
      Real.sin (k*(Real.pi/((k*L+1 : ℕ):ℝ))))/((k*L+1 : ℕ):ℝ) ≤ E ∧
    1/(k:ℝ) < ((L:ℝ) + Real.sin (Real.pi/((k*L+1 : ℕ):ℝ)) /
      Real.sin (k*(Real.pi/((k*L+1 : ℕ):ℝ))))/((k*L+1 : ℕ):ℝ) := by
  have hb : 2*k ≤ k*L+1 := by nlinarith
  have hi : Signed (k*L+1) (k*L) 1 := by
    right
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add]
    exact ZMod.natCast_self _
  refine ⟨dimension_free hd hk hb hi per eqn tight cap, ?_⟩
  have h := (spectral hk hb hi (by decide : 0 < 1) (by nlinarith : 1 < k*L+1)).1
  have pn : (0:ℝ) < ((k*L+1 : ℕ):ℝ) := by positivity
  have pk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [lt_div_iff₀ pn]
  have : 1/(k:ℝ)*((k*L+1 : ℕ):ℝ) = L + 1/k := by push_cast; field_simp
  linarith

end OAMD.BurstGap
