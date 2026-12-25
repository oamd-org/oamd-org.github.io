import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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


theorem peak (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1)
    (hz : ∀ j, z (j+n) = z j) (zero : ∑ j ∈ range n, z j = 0)
    (hu : ∀ j, ‖z j‖ = 1) :
    ∃ j < n, rho n r ≤ ‖blockSum L z j‖ := by
  have h := (energy hr hb hi hz zero).1
  have total : mass n z = n := by simp [mass,hu]
  rw [total] at h
  by_contra! bad
  have small : mass n (blockSum L z) < ∑ _j ∈ range n, rho n r ^ 2 := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro j hj
    exact pow_lt_pow_left₀ (bad j (mem_range.mp hj)) (norm_nonneg _) (by decide)
  simp only [sum_const,card_range,nsmul_eq_mul] at small
  linarith

theorem realize_peak (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1) :
    ∃ z : ℕ → ℂ, (∀ j, z (j+n) = z j) ∧ (∑ j ∈ range n, z j) = 0 ∧
      (∀ j, ‖z j‖ = 1) ∧ ∀ j, ‖blockSum L z j‖ = rho n r := by
  have rp : 0 < r := by omega
  have rl : r < n := by omega
  refine ⟨fun j => wave n r ^ j, ?_,sum_wave rp rl,?_,?_⟩
  · intro j
    simp only [pow_add,turn,mul_one]
  · intro j
    simp only [norm_pow,modulus,one_pow]
  · intro j
    simp only [blockSum,pow_add,← mul_sum,norm_mul,norm_pow,modulus,one_pow,one_mul]
    exact ((spectral hr hb hi rp rl).2.2.mpr (Or.inl rfl)).symm

theorem minimax (n L : ℕ) (lo : 1 < L) (hi : L+1 < n) (hc : L.Coprime n) :
    ∃ r : ℕ, 2 ≤ r ∧ 2*r ≤ n ∧ Signed n (r*L) 1 ∧
    ∀ B : ℝ, (∃ z : ℕ → ℂ, (∀ j, z (j+n)=z j) ∧
        (∑ j ∈ range n, z j)=0 ∧ (∀ j, ‖z j‖ = 1) ∧
        ∀ j < n, ‖blockSum L z j‖ ≤ B) ↔ rho n r ≤ B := by
  obtain ⟨r,hr,hb,hs⟩ := short_inverse L lo hi hc
  refine ⟨r,hr,hb,hs,fun B => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,zero,hu,cap⟩
    obtain ⟨j,hj,h⟩ := peak hr hb hs hz zero hu
    exact h.trans (cap j hj)
  intro cap
  obtain ⟨z,hz,zero,hu,eq⟩ := realize_peak hr hb hs
  exact ⟨z,hz,zero,hu,fun j _ => (eq j).le.trans cap⟩

noncomputable def halfAngle (x : ℂ) : ℂ :=
  Complex.exp (((x.arg / 2 : ℝ) : ℂ) * Complex.I)

theorem root_pair (x : ℂ) :
    ‖halfAngle x‖ = 1 ∧ (‖x‖:ℂ) * halfAngle x ^ 2 = x := by
  refine ⟨Complex.norm_exp_ofReal_mul_I _,?_⟩
  unfold halfAngle
  rw [sq,← Complex.exp_add]
  have e : ((x.arg/2 : ℝ):ℂ)*Complex.I+((x.arg/2 : ℝ):ℂ)*Complex.I =
      (x.arg:ℂ)*Complex.I := by push_cast; ring
  rw [e,Complex.norm_mul_exp_arg_mul_I]

theorem align (s : ℂ) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ (s * conj (x^2)).re = ‖s‖ := by
  obtain ⟨h,e⟩ := root_pair s
  refine ⟨halfAngle s,h,?_⟩
  calc
    _ = (((‖s‖:ℂ) * halfAngle s ^ 2) * conj (halfAngle s ^ 2)).re := by rw [e]
    _ = _ := by rw [mul_assoc,Complex.mul_conj',norm_pow,h]; simp

noncomputable def loss (n : ℕ) (u x : ℂ) :=
  (Real.sqrt (2/(n:ℝ)) * (u.re*x.re + u.im*x.im))^2

theorem measurement (hn : 0 < n) (u x : ℂ) (hu : ‖u‖ = 1) :
    (n:ℝ) * loss n u x = ‖x‖^2 + (u^2 * conj (x^2)).re := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : u.re^2 + u.im^2 = 1 := by linarith [Complex.sq_norm_sub_sq_re u,congrArg (fun z : ℝ => z^2) hu]
  unfold loss
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,mul_div_cancel₀ _ pn.ne']
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linarith [congrArg (fun a : ℝ => a*(x.re*x.re+x.im*x.im)) hs]

noncomputable def projected (a : ℕ → ℂ) (j : ℕ) := a j ^ 2
noncomputable def lost (n L : ℕ) (a : ℕ → ℂ) (j : ℕ) (x : ℂ) :=
  ∑ k ∈ range L, loss n (a (j+k)) x

theorem lost_formula (hn : 0 < n) (a : ℕ → ℂ) (unit : ∀ j, ‖a j‖ = 1)
    (L j : ℕ) (x : ℂ) :
    (n:ℝ) * lost n L a j x =
      L * ‖x‖^2 + (blockSum L (projected a) j * conj (x^2)).re := by
  induction L with
  | zero => simp [lost,blockSum]
  | succ L ih =>
    unfold lost blockSum at *
    rw [sum_range_succ,sum_range_succ,mul_add,ih,measurement hn _ x (unit _),
        add_mul,Complex.add_re,Nat.cast_succ,projected]
    ring


variable {a : ℕ → ℂ}

theorem cap_equiv (hn : 0 < n) (unit : ∀ j, ‖a j‖ = 1) (L j : ℕ) (B : ℝ) :
    (∀ x : ℂ, lost n L a j x ≤ B * ‖x‖^2) ↔
    ‖blockSum L (projected a) j‖ ≤ n*B-L := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · intro cap
    obtain ⟨x,hx,he⟩ := align (blockSum L (projected a) j)
    have h := mul_le_mul_of_nonneg_left (cap x) pn.le
    rw [lost_formula hn a unit,he,hx] at h
    linarith
  intro bound x
  have he := Complex.re_le_norm (blockSum L (projected a) j * conj (x^2))
  rw [norm_mul,RCLike.norm_conj,norm_pow] at he
  apply (mul_le_mul_iff_right₀ pn).mp
  rw [lost_formula hn a unit]
  linarith [mul_le_mul_of_nonneg_right bound (sq_nonneg ‖x‖)]

theorem parseval_equiv (hn : 0 < n) (unit : ∀ j, ‖a j‖ = 1) :
    (∀ x : ℂ, lost n n a 0 x = ‖x‖^2) ↔ ∑ j ∈ range n, projected a j = 0 := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    have cap := (cap_equiv hn unit n 0 1).mp (fun x => by rw [h,one_mul])
    simpa [blockSum] using cap
  intro h x
  have eq : blockSum n (projected a) 0 = 0 := by simpa [blockSum] using h
  apply (mul_right_inj' pn.ne').mp
  rw [lost_formula hn a unit,eq,zero_mul,Complex.zero_re,add_zero]

def Frame (n : ℕ) (a : ℕ → ℂ) : Prop :=
  (∀ j, a (j+n) = a j) ∧ (∀ j, ‖a j‖ = 1) ∧ ∀ x, lost n n a 0 x = ‖x‖^2

def CanDo (n L : ℕ) (B : ℝ) : Prop :=
  ∃ a, Frame n a ∧ ∀ j < n, ∀ x, lost n L a j x ≤ B * ‖x‖^2

theorem sharp_planar (hr : 2 ≤ r) (hb : 2*r ≤ n) (hi : Signed n (r*L) 1) (B : ℝ) :
    CanDo n L B ↔ ((L:ℝ) + rho n r)/n ≤ B := by
  have hn : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ pn]
  constructor
  · rintro ⟨a,⟨period,unit,norm⟩,allcap⟩
    have zero := (parseval_equiv hn unit).mp norm
    have hz : ∀ j, projected a (j+n) = projected a j := by simp [projected,period]
    have hu : ∀ j, ‖projected a j‖ = 1 := by simp [projected,norm_pow,unit]
    obtain ⟨j,hj,lower⟩ := peak hr hb hi hz zero hu
    have upper := (cap_equiv hn unit L j B).mp (allcap j hj)
    linarith
  intro cap
  obtain ⟨z,hz,zero,hu,hc⟩ := realize_peak hr hb hi
  let a : ℕ → ℂ := fun j => halfAngle (z j)
  have unit : ∀ j, ‖a j‖ = 1 := fun j => (root_pair (z j)).1
  have proj : projected a = z := by
    funext j
    have e := (root_pair (z j)).2
    rw [hu,Complex.ofReal_one,one_mul] at e
    exact e
  refine ⟨a,⟨?_,unit,(parseval_equiv hn unit).mpr (by rw [proj,zero])⟩,?_⟩
  · intro j
    simp [a,hz]
  intro j _
  apply (cap_equiv hn unit L j B).mpr
  rw [proj,hc]
  linarith

theorem optimum (n L : ℕ) (lo : 1 < L) (hi : L+1 < n) (hc : L.Coprime n) :
    ∃ r : ℕ, 2 ≤ r ∧ 2*r ≤ n ∧ Signed n (r*L) 1 ∧
      ∀ B : ℝ, CanDo n L B ↔ ((L:ℝ) + rho n r)/n ≤ B := by
  obtain ⟨r,hr,hb,hs⟩ := short_inverse L lo hi hc
  exact ⟨r,hr,hb,hs,sharp_planar hr hb hs⟩


theorem strict_cost (k L : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ L) :
    ¬ CanDo (k*L+1) L (1/k) := by
  let N := k*L+1
  have hb : 2*k ≤ N := by unfold N; nlinarith
  have hi : Signed N (k*L) 1 := by
    right
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add]
    exact ZMod.natCast_self N
  have cost := (spectral hk hb hi (by decide : 0 < 1) (by omega : 1 < N)).1
  have pn : 0 < (N:ℝ) := by unfold N; positivity
  have pk : 0 < (k:ℝ) := by positivity
  intro h
  have bound := (div_le_iff₀ pn).mp ((sharp_planar hk hb hi _).mp h)
  have hn : (N:ℝ) = (k:ℝ)*L+1 := by unfold N; push_cast; rfl
  rw [hn,show 1/(k:ℝ) * ((k:ℝ)*L+1) = L+1/k by field_simp] at bound
  unfold rho at bound
  linarith

theorem real_inputs (n L : ℕ) (B : ℝ) :
    CanDo n L B ↔ ∃ a : ℕ → ℂ, (∀ j, a (j+n) = a j) ∧ (∀ j, ‖a j‖ = 1) ∧
      (∀ x y : ℝ, (∑ k ∈ range n,
        (Real.sqrt (2/(n:ℝ)) * ((a k).re*x+(a k).im*y))^2) = x^2+y^2) ∧
      ∀ j < n, ∀ x y : ℝ, (∑ k ∈ range L,
        (Real.sqrt (2/(n:ℝ)) * ((a (j+k)).re*x+(a (j+k)).im*y))^2) ≤ B*(x^2+y^2) := by
  have he (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  constructor
  · rintro ⟨a,⟨p,u,h⟩,c⟩
    refine ⟨a,p,u,fun x y => ?_,fun j hj x y => ?_⟩
    · simpa only [lost,loss,Nat.zero_add,he] using h ⟨x,y⟩
    · simpa only [lost,loss,he] using c j hj ⟨x,y⟩
  rintro ⟨a,p,u,h,c⟩
  refine ⟨a,⟨p,u,?_⟩,?_⟩
  · rintro ⟨x,y⟩
    simpa only [lost,loss,Nat.zero_add,he] using h x y
  intro j hj
  rintro ⟨x,y⟩
  simpa only [lost,loss,he] using c j hj x y

theorem achievable (hn : 0 < n) (hp : 0 < m) (ml : m < n)
    {B : ℝ} (h : mag n (L*m) / mag n m ≤ n*B-L) : CanDo n L B := by
  let b : ℕ → ℂ := fun j => halfAngle (wave n m ^ j)
  have unit : ∀ j, ‖b j‖ = 1 := fun j => (root_pair _).1
  have proj : projected b = fun j => wave n m ^ j := by
    funext j
    have e := (root_pair (wave n m ^ j)).2
    rw [norm_pow,modulus,one_pow,Complex.ofReal_one,one_mul] at e
    exact e
  refine ⟨b,⟨?_,unit,(parseval_equiv hn unit).mpr (by rw [proj]; exact sum_wave hp ml)⟩,?_⟩
  · intro j
    simp [b,pow_add,turn]
  intro j _
  apply (cap_equiv hn unit L j B).mpr
  rw [proj]
  simp only [blockSum,pow_add,← mul_sum,norm_mul,norm_pow,modulus,one_pow,one_mul]
  rw [gain L hp ml]
  exact h

theorem shared_factor (hn : 0 < n) (hg : 1 < L.gcd n) (B : ℝ) :
    CanDo n L B ↔ (L:ℝ)/n ≤ B := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ pn]
  constructor
  · rintro ⟨a,⟨_,unit,_⟩,cap⟩
    have bound := (cap_equiv hn unit L 0 B).mp (cap 0 hn)
    linarith [norm_nonneg (blockSum L (projected a) 0)]
  intro cap
  let g := L.gcd n
  have d : g ∣ n := Nat.gcd_dvd_right L n
  have hp : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn d) (by omega)
  have ml : n/g < n := Nat.div_lt_self hn hg
  have eq : n ∣ L*(n/g) := by
    obtain ⟨k,hk⟩ : g ∣ L := Nat.gcd_dvd_left L n
    exact ⟨k,by rw [hk,mul_comm g k,mul_assoc,Nat.mul_div_cancel' d,mul_comm]⟩
  have he : (↑(L*(n/g)) : ZMod n) = ↑(0:ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr eq)
  apply achievable hn hp ml
  rw [period_mag hn he,show mag n 0 = 0 by simp [mag],zero_div]
  linarith

theorem end_norm (hend : L=1 ∨ L+1=n)
    (period : ∀ j, z (j+n)=z j) (zero : ∑ j ∈ range n, z j = 0)
    (unit : ∀ j, ‖z j‖ = 1) (j : ℕ) : ‖blockSum L z j‖ = 1 := by
  rcases hend with h|h
  · simp [blockSum,h,unit]
  have sum : blockSum L z j + z (j+L) = 0 := by
    unfold blockSum
    rw [← sum_range_succ (fun k => z (j+k)) L,h]
    simpa only [Nat.add_comm j] using (rotate period j).trans zero
  rw [eq_neg_of_add_eq_zero_left sum,norm_neg,unit]


theorem endpoint (hn : 1 < n) (hend : L=1 ∨ L+1=n) (B : ℝ) :
    CanDo n L B ↔ ((L:ℝ)+1)/n ≤ B := by
  have hp : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ pn]
  constructor
  · rintro ⟨a,⟨p,u,h⟩,cap⟩
    have zero := (parseval_equiv hp u).mp h
    have per : ∀ j, projected a (j+n) = projected a j := by simp [projected,p]
    have un : ∀ j, ‖projected a j‖ = 1 := by simp [projected,norm_pow,u]
    have bound := (cap_equiv hp u L 0 B).mp (cap 0 hp)
    rw [end_norm hend per zero un] at bound
    linarith
  intro cap
  have eq : Signed n (L*1) 1 := by
    rw [mul_one]
    rcases hend with h|h
    · exact Or.inl (by rw [h])
    right
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,h,ZMod.natCast_self]
  apply achievable hp (by decide : 0 < 1) hn
  have hmag : 0 < mag n 1 := abs_pos.mpr (mag_pos (by decide : 0 < 1) hn).ne'
  rw [signed_mag hp eq,div_self hmag.ne']
  linarith

theorem full_value (n L : ℕ) (lo : 0 < L) (hi : L < n) :
    (1 < L.gcd n → ∀ B : ℝ, CanDo n L B ↔ (L:ℝ)/n ≤ B) ∧
    (L.Coprime n → ∃ r : ℕ, 1 ≤ r ∧ 2*r ≤ n ∧ Signed n (r*L) 1 ∧
      ∀ B : ℝ, CanDo n L B ↔ ((L:ℝ) + rho n r)/n ≤ B) := by
  have hn : 1 < n := by omega
  refine ⟨shared_factor (by omega),?_⟩
  intro hc
  by_cases he : L=1 ∨ L+1=n
  · have inv : Signed n (1*L) 1 := by
      rw [one_mul]
      rcases he with e|e
      · exact Or.inl (by rw [e])
      right
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,e,ZMod.natCast_self]
    refine ⟨1,le_rfl,by omega,inv,fun B => ?_⟩
    have sp : 0 < sin (π/n) := by simpa using mag_pos (by decide : 0 < 1) hn
    rw [endpoint hn he,rho,Nat.cast_one,one_mul,div_self sp.ne']
  obtain ⟨r,hr,hb,hs,h⟩ := optimum n L (by omega) (by omega) hc
  exact ⟨r,by omega,hb,hs,h⟩

end OAMD.Burst
