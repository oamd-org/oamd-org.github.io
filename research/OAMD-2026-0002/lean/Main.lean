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

namespace OAMD.Outer
noncomputable section

def C (t : ℝ) := 3*t^3*(3*t+2)
def D (t : ℝ) := C t*(2*t+1)^2
def K (t : ℝ) := (t+2)*(7*t^3-16*t^2-28*t-8)
def B (t : ℝ) := 2*t^2*(7*t^2+4*t-2)
def L (t : ℝ) := 4*t^2*(2*t+1)^2
def F (t : ℝ) := 12*t^3*(t+1)
def G (t : ℝ) := K t+B t+L t-C t
def M (t u : ℝ) := C t+F t*u-G t*u^2
def opt (t : ℝ) := if 2*G t ≤ F t then 1 else F t/(2*G t)
def plus (a u : ℝ) :=
  -4*(13*a^2+10*a+1)*u^2+4*(a+1)^2*(4*a^2+7*a+1)*u-3*(a+1)^3*(3*a+1)
def minus (a u : ℝ) :=
  4*a*(7*a^3+24*a^2+15*a+2)*u^2-12*a*(a+1)^3*u-3*(a+1)^3*(3*a+1)

theorem denominator (t : ℝ) (ht : 1 ≤ t) :
    D t = 3*((-1-t)+1)^3*(2*(-1-t)+1)^2*(3*(-1-t)+1) ∧ 0 < D t := by
  have : 0 < t := by linarith
  unfold D C
  exact ⟨by ring, by positivity⟩

theorem identities (t u : ℝ) :
    minus (-1-t) u = -M t u ∧
    plus (-1-t) u = K t*u^2+B t*u*(1-u)-(1-u)*(C t+(L t-C t)*u) := by
  unfold minus plus M G K B L F C
  constructor <;> ring

theorem maximum (t : ℝ) (ht : 1 ≤ t) :
    (0 ≤ opt t ∧ opt t ≤ 1) ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → M t u ≤ M t (opt t) := by
  have tp : 0 < t := by linarith
  have fp : 0 < F t := by unfold F; positivity
  unfold opt
  split
  next h =>
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    intro u hu hl
    have aux : 0 ≤ F t-G t*(1+u) := by
      nlinarith only [mul_nonneg fp.le (sub_nonneg.mpr hl),
        mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+u by linarith)]
    unfold M
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) aux]
  next h =>
    have gp : 0 < G t := by linarith
    have hp : 0 < 2*G t := by positivity
    refine ⟨⟨by positivity, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
    intro u _ _
    have eq : 2*G t*(F t/(2*G t)) = F t := mul_div_cancel₀ _ hp.ne'
    unfold M
    nlinarith only [mul_nonneg gp.le (sq_nonneg (u-F t/(2*G t))),
      congrArg (fun v => v*(u-F t/(2*G t))) eq]

theorem sandwich (t u : ℝ) (ht : 1 ≤ t) (hu : 0 ≤ u) (hl : u ≤ 1) :
    minus (-1-t) u ≤ plus (-1-t) u ∧ plus (-1-t) u ≤ C t := by
  have tp : 0 < t := by linarith
  have bp : 0 < B t := by
    have : 0 < 7*t^2+4*t-2 := by nlinarith
    unfold B
    positivity
  have du : 0 ≤ 1-u := sub_nonneg.mpr hl
  constructor
  · have diff : plus (-1-t) u - minus (-1-t) u = 2*B t*u*(1-u) := by
      unfold plus minus B
      ring
    exact sub_nonneg.mp (diff.symm ▸ (by positivity : 0 ≤ 2*B t*u*(1-u)))
  have id : C t-plus (-1-t) u =
      2*C t*(1-u)^2 + 4*t^2*(5*t^2+5*t+2)*u*(1-u) +
      (2*t^4+8*t^3+60*t^2+64*t+16)*u^2 := by
    unfold C plus
    ring
  apply sub_nonneg.mp
  rw [id]
  unfold C
  positivity

theorem sharp (t : ℝ) (ht : 1 ≤ t) :
    (0 ≤ opt t ∧ opt t ≤ 1) ∧ |minus (-1-t) (opt t)| = M t (opt t) ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |minus (-1-t) u| ≤ M t (opt t) ∧ |plus (-1-t) u| ≤ M t (opt t) := by
  obtain ⟨ho,ub⟩ := maximum t ht
  have low : C t ≤ M t (opt t) := by simpa [M] using ub 0 le_rfl zero_le_one
  have tp : 0 < t := by linarith
  have pos : 0 ≤ M t (opt t) := le_trans (by unfold C; positivity) low
  refine ⟨ho, ?_, ?_⟩
  · rw [(identities t (opt t)).1, abs_neg, abs_of_nonneg pos]
  intro u hu hl
  obtain ⟨hs,hc⟩ := sandwich t u ht hu hl
  have mn : -M t (opt t) ≤ minus (-1-t) u := by
    rw [(identities t u).1]
    exact neg_le_neg (ub u hu hl)
  exact ⟨abs_le.mpr ⟨mn, hs.trans (hc.trans low)⟩,
    abs_le.mpr ⟨mn.trans hs, hc.trans low⟩⟩

theorem examples :
    opt 1 = 1 ∧ M 1 (opt 1) / D 1 = 1 ∧
    opt 2 = 3/4 ∧ M 2 (opt 2) / D 2 = 1/16 := by
  norm_num [M, opt, D, F, G, K, B, C, L]

end
end OAMD.Outer

namespace OAMD.Disk
noncomputable section

def P (a d e s w : ℝ) := (a+e*w)^2+d^2*w+2*d*(a-e*w)*s-4*a*e*s^2
def Q (a d e j : ℝ) (x y : ℂ) :=
  (a:ℂ)+d*x-e*x^2+((j*(1-‖x‖^2):ℝ):ℂ)*y
def U (a d e : ℝ) := (a+e)*Real.sqrt (1+d^2/(4*a*e))

theorem normIdentity (a d e : ℝ) (x : ℂ) :
    ‖(a:ℂ)+d*x-e*x^2‖^2 = P a d e x.re (‖x‖^2) := by
  unfold P
  simp only [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, pow_two,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem interpolate (a d e R s w : ℝ) (he : 0 < e) (hr : 0 ≤ R)
    (circle : ∀ v : ℝ, -1 ≤ v → v ≤ 1 → P a d e v 1 ≤ R^2)
    (hd : 0 ≤ d) (hs : s^2 ≤ w) (hw : w ≤ 1) :
    0 ≤ R-e*(1-w) ∧ P a d e s w ≤ (R-e*(1-w))^2 := by
  have sl : -1 ≤ s := by nlinarith
  have su : s ≤ 1 := by nlinarith
  have h := circle s sl su
  have h0 := circle 0 (by norm_num) (by norm_num)
  have hm := circle (-1) le_rfl (by norm_num)
  unfold P at h h0 hm
  have r1 : a+e ≤ R := by nlinarith [sq_nonneg d]
  have r2 : e+d-a ≤ R := by nlinarith
  have r3 : a+e+d*s-2*e*s^2 ≤ R := by
    have q : (a+e+d*s-2*e*s^2)^2 ≤ R^2 := by
      nlinarith only [h, mul_nonneg (show 0 ≤ 1-s^2 by linarith) (sq_nonneg (d-2*e*s))]
    nlinarith
  have r4 : e-a-d*s ≤ R := by nlinarith only [r2, mul_nonneg hd (show 0 ≤ 1+s by linarith)]
  have r5 : 0 ≤ R-e*(1-w) := by
    nlinarith [mul_nonneg he.le (show 0 ≤ w by nlinarith)]
  refine ⟨r5, ?_⟩
  have atLeft : 0 ≤ (R-e*(1-s^2))^2-P a d e s (s^2) := by
    unfold P
    nlinarith only [mul_nonneg (sub_nonneg.mpr r3) (sub_nonneg.mpr r4)]
  have atRight := sub_nonneg.mpr (circle s sl su)
  rcases eq_or_lt_of_le (hs.trans hw) with eq | lt
  · have : w = 1 := by linarith
    simpa [this] using circle s sl su
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr lt)
  unfold P at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) atLeft,
    mul_nonneg (sub_nonneg.mpr hs) atRight]

theorem transfer (a d e j R : ℝ) (hd : 0 ≤ d) (he : 0 < e) (hj : 0 ≤ j)
    (hje : j ≤ e) (hr : 0 ≤ R)
    (circle : ∀ v : ℝ, -1 ≤ v → v ≤ 1 → P a d e v 1 ≤ R^2)
    (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖Q a d e j x y‖ ≤ R := by
  have hs : x.re^2 ≤ ‖x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have hw : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  obtain ⟨r,h⟩ := interpolate a d e R x.re (‖x‖^2) he hr circle hd hs hw
  rw [← normIdentity] at h
  have bound : ‖(a:ℂ)+d*x-e*x^2‖ ≤ R-e*(1-‖x‖^2) := by nlinarith
  have hjp := mul_nonneg hj (sub_nonneg.mpr hw)
  unfold Q
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hjp]
  linarith [mul_le_of_le_one_right hjp hy,
    mul_le_mul_of_nonneg_right hje (sub_nonneg.mpr hw)]

theorem square (a d e s : ℝ) (ha : 0 < a) (he : 0 < e) :
    4*a*e*((U a d e)^2-P a d e s 1) = (4*a*e*s+d*(e-a))^2 := by
  unfold U P
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+d^2/(4*a*e))]
  field_simp
  ring

theorem upper (a d e j : ℝ) (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hj : 0 ≤ j) (hje : j ≤ e) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖Q a d e j x y‖ ≤ U a d e := by
  refine transfer a d e j _ hd.le he hj hje (by unfold U; positivity) ?_ x y hx hy
  intro s _ _
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a*e by positivity)
  rw [square a d e s ha he]
  exact sq_nonneg _

theorem edge (a d e j : ℝ) (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hj : 0 ≤ j) (hje : j ≤ e) (hc : 4*a*e ≤ d*(e-a)) :
    (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖Q a d e j x y‖ ≤ e+d-a) ∧
    (∀ y : ℂ, ‖Q a d e j (-1) y‖ = e+d-a) := by
  have ea := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < 4*a*e) hc) hd.le
  have rp : 0 ≤ e+d-a := by linarith
  constructor
  · intro x y hx hy
    refine transfer a d e j _ hd.le he hj hje rp ?_ x y hx hy
    intro s sl _
    have hs : 0 ≤ 1+s := by linarith
    have diff : (e+d-a)^2-P a d e s 1 =
        2*(1+s)*(d*(e-a)-4*a*e+2*a*e*(1+s)) := by unfold P; ring
    apply le_of_sub_nonneg
    rw [diff]
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hc) (by positivity))
  intro y
  have eq : Q a d e j (-1) y = -((e+d-a:ℝ):ℂ) := by
    unfold Q
    rw [norm_neg,norm_one]
    push_cast
    ring
  rw [eq,norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg rp]

theorem transition (a d e : ℝ) (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hc : 4*a*e = d*(e-a)) : U a d e = e+d-a := by
  have h := square a d e (-1) ha he
  rw [← hc] at h
  have eq : (U a d e)^2-P a d e (-1) 1 = 0 := by
    apply (mul_eq_zero.mp (show 4*a*e*((U a d e)^2-P a d e (-1) 1) = 0 by
      rw [h]; ring)).resolve_left (by positivity)
  have ea := pos_of_mul_pos_right (show 0 < d*(e-a) by rw [← hc]; positivity) hd.le
  have up : 0 < U a d e := by unfold U; positivity
  unfold P at eq
  nlinarith

end
end OAMD.Disk

namespace OAMD.Joint
open OAMD.Outer OAMD.Disk
noncomputable section

def T (t u : ℝ) := C t+(L t-C t)*u
def A (t u : ℝ) := K t*u^2
def W (t u : ℝ) := B t*u*(1-u)
def E (t u : ℝ) := (1-u)*T t u
def J (t r : ℝ) := L t*r*(1-r^2)
def jet (t r : ℝ) (x y : ℂ) := Q (A t (r^2)) (W t (r^2)) (E t (r^2)) (J t r) x y

variable {t r u : ℝ}

theorem constants (ht : 1 ≤ t) : 0 < C t ∧ 0 < L t ∧ 0 < B t ∧ K t+C t < L t := by
  have tp : 0 < t := by linarith
  have bp : 0 < 7*t^2+4*t-2 := by nlinarith
  unfold C L B K
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  linarith only [show 0 < 4*(3*t^3+16*t^2+16*t+4) by positivity]

theorem Tpos (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : u < 1) : 0 < T t u := by
  obtain ⟨cp,lp,_,_⟩ := constants ht
  unfold T
  nlinarith only [mul_pos cp (sub_pos.mpr hv), mul_nonneg lp.le hu]

theorem equalsM (t u : ℝ) : E t u+W t u-A t u = M t u := by
  unfold E W A T M F G K B C L
  ring

theorem triangle (a d e j : ℝ) (ha : a ≤ 0) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hj : 0 ≤ j) (diff : 0 ≤ d+2*(e-j)) (x y : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖Q a d e j x y‖ ≤ e+d-a := by
  have hp := norm_nonneg x
  have sj : 0 ≤ j*(1-‖x‖^2) := mul_nonneg hj (by nlinarith)
  have weight : 0 ≤ d+(e-j)*(1+‖x‖) := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hx),
      mul_nonneg diff (show 0 ≤ 1+‖x‖ by positivity)]
  unfold Q
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos ha,abs_of_nonneg hd,abs_of_nonneg he,abs_of_nonneg hj,
    abs_of_nonneg (show 0 ≤ 1-‖x‖^2 by nlinarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) weight,mul_le_of_le_one_right sj hy]

theorem discriminant (ht : 1 ≤ t) :
    0 < 2*C t*(B t+2*L t-2*C t)-L t^2 := by
  have tp : 0 < t := by linarith
  have q : 0 < 31*t^4+41*t^3+3*t^2-10*t-2 := by
    have h2 : 1 ≤ t^2 := by nlinarith
    nlinarith only [ht, h2, mul_le_mul_of_nonneg_right h2 tp.le, sq_nonneg (t^2)]
  have eq : 2*C t*(B t+2*L t-2*C t)-L t^2 =
      8*t^4*(31*t^4+41*t^3+3*t^2-10*t-2) := by unfold C B L; ring
  rw [eq]
  positivity

theorem slack (ht : 1 ≤ t) (hr : r^2 ≤ 1) :
    0 ≤ W t (r^2)+2*(E t (r^2)-J t r) := by
  have cp := (constants ht).1
  have h : 0 ≤ 2*C t-2*L t*r+(B t+2*L t-2*C t)*r^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*C t by positivity)
    nlinarith only [sq_nonneg (2*C t-L t*r),mul_nonneg (discriminant ht).le (sq_nonneg r)]
  unfold W E T J
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) h]

theorem large (ht : 1 ≤ t) (hk : 0 < K t) : L t < 2*C t := by
  have tp : 0 < t := by linarith
  have three : 3 < t := by
    by_contra! h
    unfold K at hk
    have aux := pos_of_mul_pos_right hk (show 0 ≤ t+2 by linarith)
    nlinarith only [aux,ht,mul_le_mul_of_nonneg_right h (sq_nonneg t),
      mul_le_mul_of_nonneg_right h tp.le]
  have q : 0 < t^2-2*t-2 := by nlinarith
  unfold L C
  linarith only [show 0 < 2*t^2*(t^2-2*t-2) by positivity]

theorem jBound (ht : 1 ≤ t) (hk : 0 < K t) (hr : 0 ≤ r) (hs : r ≤ 1) :
    J t r ≤ E t (r^2) := by
  have cp := (constants ht).1
  have h : 0 ≤ C t-(L t-C t)*r := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (large ht hk).le) hr,
      mul_nonneg cp.le (sub_nonneg.mpr hs)]
  unfold J E T
  nlinarith only [mul_nonneg (show 0 ≤ 1-r^2 by nlinarith)
    (mul_nonneg (sub_nonneg.mpr hs) h)]


def H (t u : ℝ) := B t*(E t u-A t u)-4*K t*u*T t u
def V (t u : ℝ) := (A t u+E t u)*Real.sqrt (1+B t^2*(1-u)/(4*K t*T t u))

theorem factor (t u : ℝ) :
    W t u*(E t u-A t u)-4*A t u*E t u = u*(1-u)*H t u := by
  unfold H W A E
  ring

theorem interior (ht : 1 ≤ t) (hk : 0 < K t) (hu : 0 < u) (hv : u < 1) :
    0 < A t u ∧ 0 < W t u ∧ 0 < E t u := by
  have bp := (constants ht).2.2.1
  have tp := Tpos ht hu.le hv
  have vp := sub_pos.mpr hv
  unfold A W E
  exact ⟨by positivity,by positivity,by positivity⟩

theorem toV (ht : 1 ≤ t) (hk : 0 < K t) (hu : 0 < u) (hv : u < 1) :
    U (A t u) (W t u) (E t u) = V t u := by
  have tp := Tpos ht hu.le hv
  have vp := sub_pos.mpr hv
  have eq : W t u^2/(4*A t u*E t u) = B t^2*(1-u)/(4*K t*T t u) := by
    unfold W A E
    field_simp
  unfold V U
  rw [eq]

theorem decreasing (ht : 1 ≤ t) (hk : 0 < K t) {w : ℝ}
    (hw : 0 < w) (hwu : w ≤ u) (hv : u < 1) : V t u ≤ V t w := by
  have hu := hw.trans_le hwu
  have hw1 := hwu.trans_lt hv
  obtain ⟨_,lp,_,kl⟩ := constants ht
  have lc := large ht hk
  have tw := Tpos ht hw.le hw1
  have tu := Tpos ht hu.le hv
  obtain ⟨aw,_,ew⟩ := interior ht hk hw hw1
  have base : A t u+E t u ≤ A t w+E t w := by
    unfold A E T
    nlinarith only [mul_nonneg (sub_nonneg.mpr lc.le) (sub_nonneg.mpr hwu),
      mul_nonneg (sub_nonneg.mpr kl.le) (show 0 ≤ u^2-w^2 by nlinarith)]
  have ratio : B t^2*(1-u)/(4*K t*T t u) ≤ B t^2*(1-w)/(4*K t*T t w) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    unfold T
    nlinarith only [show 0 ≤ 4*K t*B t^2*L t*(u-w) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hwu)]
  exact mul_le_mul base (Real.sqrt_le_sqrt (add_le_add le_rfl ratio))
    (Real.sqrt_nonneg _) (add_pos aw ew).le

theorem crossing (ht : 1 ≤ t) (hu : 0 < u) (hn : H t u < 0) :
    ∃ w : ℝ, 0 < w ∧ w < u ∧ H t w = 0 := by
  obtain ⟨cp,_,bp,_⟩ := constants ht
  have hp : 0 < H t 0 := by simpa [H,E,T,A] using mul_pos bp cp
  have cont : Continuous (H t) := by unfold H E T A; fun_prop
  obtain ⟨w,hw,hz⟩ := intermediate_value_Icc' hu.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (H t u) (H t 0) from ⟨hn.le,hp.le⟩)
  exact ⟨w,lt_of_le_of_ne hw.1 (by intro h; rw [← h] at hz; exact hp.ne hz.symm),
    lt_of_le_of_ne hw.2 (by intro h; rw [h] at hz; exact hn.ne hz),hz⟩


theorem positiveCase (ht : 1 ≤ t) (hk : 0 < K t) (hu : 0 < u) (hv : u < 1)
    (j : ℝ) (hj : 0 ≤ j) (hje : j ≤ E t u)
    (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖Q (A t u) (W t u) (E t u) j x y‖ ≤ M t (opt t) := by
  obtain ⟨ap,dp,ep⟩ := interior ht hk hu hv
  have mx := (maximum t ht).2
  rcases le_or_gt 0 (H t u) with h|h
  · have cond : 4*A t u*E t u ≤ W t u*(E t u-A t u) := by
      apply sub_nonneg.mp
      rw [factor]
      exact mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hv.le)) h
    have up := (edge _ _ _ _ ap dp ep hj hje cond).1 x y hx hy
    rw [equalsM] at up
    exact up.trans (mx u hu.le hv.le)
  obtain ⟨w,hw,hwu,hz⟩ := crossing ht hu h
  have hw1 := hwu.trans hv
  obtain ⟨aw,dw,ew⟩ := interior ht hk hw hw1
  have eq : 4*A t w*E t w = W t w*(E t w-A t w) := by
    have q := factor t w
    rw [hz,mul_zero] at q
    exact (sub_eq_zero.mp q).symm
  apply (Disk.upper _ _ _ _ ap dp ep hj hje x y hx hy).trans
  rw [toV ht hk hu hv]
  apply (decreasing ht hk hw hwu.le hv).trans
  rw [← toV ht hk hw hw1, transition _ _ _ aw dw ew eq, equalsM]
  exact mx w hw.le hw1.le

theorem bound (ht : 1 ≤ t) (hr : 0 ≤ r) (hs : r ≤ 1)
    (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖jet t r x y‖ ≤ M t (opt t) := by
  have hu := sq_nonneg r
  have hv : r^2 ≤ 1 := by nlinarith
  obtain ⟨cp,lp,bp,kl⟩ := constants ht
  have mx := (maximum t ht).2
  have vp := sub_nonneg.mpr hv
  have dp : 0 ≤ W t (r^2) := by unfold W; positivity
  have jp : 0 ≤ J t r := by unfold J; positivity
  have ep : 0 ≤ E t (r^2) := by
    apply mul_nonneg vp
    unfold T
    nlinarith only [mul_nonneg cp.le vp,mul_nonneg lp.le hu]
  by_cases hp : A t (r^2) ≤ 0
  · have up := triangle _ _ _ _ hp dp ep jp (slack ht hv) x y hx hy
    rw [equalsM] at up
    exact up.trans (mx _ hu hv)
  have ap := lt_of_not_ge hp
  have hk : 0 < K t := pos_of_mul_pos_left ap (sq_nonneg _)
  have rp : 0 < r^2 := lt_of_le_of_ne hu (by
    intro h; unfold A at ap; rw [← h] at ap; simp at ap)
  rcases eq_or_lt_of_le hv with h|h
  · have jm : J t r = 0 := by simp [J,h]
    have cc := mx 0 le_rfl zero_le_one
    have kc : K t ≤ C t := by linarith only [kl,large ht hk]
    have goal : K t ≤ M t (opt t) := kc.trans (by simpa [M] using cc)
    simpa [jet, jm, h, Q,A,W,E,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] using goal
  exact positiveCase ht hk rp h _ jp (jBound ht hk hr hs) x y hx hy

theorem attained (ht : 1 ≤ t) :
    0 ≤ Real.sqrt (opt t) ∧ Real.sqrt (opt t) ≤ 1 ∧
    ‖jet t (Real.sqrt (opt t)) (-1) 0‖ = M t (opt t) := by
  obtain ⟨⟨lo,hi⟩,mx⟩ := maximum t ht
  have cp := (constants ht).1
  have pos : 0 ≤ M t (opt t) :=
    le_trans cp.le (by simpa [M] using mx 0 le_rfl zero_le_one)
  have js : jet t (Real.sqrt (opt t)) (-1) 0 = -((M t (opt t):ℝ):ℂ) := by
    unfold jet Q
    rw [Real.sq_sqrt lo, ← equalsM]
    push_cast
    ring
  have sr := Real.sqrt_nonneg (opt t)
  have sq := Real.sq_sqrt lo
  refine ⟨sr, by nlinarith, ?_⟩
  rw [js,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]

theorem greatest (ht : 1 ≤ t) :
    IsGreatest {v : ℝ | ∃ (r : ℝ) (x y : ℂ), 0 ≤ r ∧ r ≤ 1 ∧
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ v = ‖jet t r x y‖} (M t (opt t)) := by
  obtain ⟨rp,ru,eq⟩ := attained ht
  refine ⟨⟨_, -1, 0, rp, ru, by simp, by simp, eq.symm⟩, ?_⟩
  rintro v ⟨r,x,y,hr,hs,hx,hy,rfl⟩
  exact bound ht hr hs x y hx hy

end
end OAMD.Joint

namespace OAMD.Hankel
noncomputable section

def numerator (a u : ℝ) : ℝ :=
  -4*(13*a^2+10*a+1)*u^2+4*(a+1)^2*(4*a^2+7*a+1)*u-3*(a+1)^3*(3*a+1)

def denom (a : ℝ) : ℝ := 3*(a+1)^3*(2*a+1)^2*(3*a+1)
def branch (a u : ℝ) : ℝ := |numerator a u / denom a|

theorem zeroEndpoint (a : ℝ) (lo : -1 < a) (hi : a < 0)
    (h2 : 2*a+1 ≠ 0) (h3 : 3*a+1 ≠ 0) : 1 < branch a 0 := by
  have h1 : a+1 ≠ 0 := by linarith
  have h : numerator a 0 / denom a = -(1/(2*a+1)^2) := by
    unfold numerator denom
    have dn := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0)
      (pow_ne_zero 3 h1)) (pow_ne_zero 2 h2)) h3
    rw [← neg_div,div_eq_div_iff dn (pow_ne_zero 2 h2)]
    ring
  unfold branch
  rw [h,abs_neg,abs_of_pos (by positivity : 0 < 1/(2*a+1)^2)]
  apply (one_lt_div (sq_pos_of_ne_zero h2)).mpr
  nlinarith only [mul_neg_of_neg_of_pos hi (show 0 < a+1 by linarith)]

theorem oneEndpoint (a : ℝ) (lo : -2 < a) (hi : a < -1) :
    1 < branch a 1 := by
  let x := -1-a
  have xp : 0 < x := by unfold x; linarith
  have ap : 0 < a+2 := by linarith
  have id : numerator a 1 + denom a =
      -(a+2)*(16+80*x+140*x^2+136*x^3+96*x^4+36*x^5) := by
    unfold x numerator denom
    ring
  have neg : numerator a 1 + denom a < 0 := by
    rw [id]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ap) (by positivity)
  have dp : 0 < denom a := by
    have e : denom a = 3*x^3*(2*x+1)^2*(3*x+2) := by unfold denom x; ring
    rw [e]
    positivity
  unfold branch
  apply lt_of_lt_of_le _ (neg_le_abs _)
  rw [lt_neg,div_lt_iff₀ dp]
  linarith

theorem endpointGap (a : ℝ) (lo : -2 < a) (hi : a < 0)
    (h1 : a+1 ≠ 0) (h2 : 2*a+1 ≠ 0) (h3 : 3*a+1 ≠ 0) :
    1 < branch a 0 ∨ 1 < branch a 1 := by
  rcases lt_or_gt_of_ne (show a ≠ -1 by intro e; apply h1; rw [e]; norm_num) with h|h
  · exact Or.inr (oneEndpoint a lo h)
  exact Or.inl (zeroEndpoint a h hi h2 h3)

theorem strictObstruction (a q : ℝ) (S : Set ℝ) (ne : S.Nonempty)
    (bound : ∀ v ∈ S, v ≤ 1)
    (lo : -2 < a) (hi : a < 0)
    (h1 : a+1 ≠ 0) (h2 : 2*a+1 ≠ 0) (h3 : 3*a+1 ≠ 0)
    (dom : ∀ u ∈ Set.Icc (0:ℝ) 1, branch a u ≤ q) :
    sSup S < q := by
  have ub := csSup_le ne bound
  apply lt_of_le_of_lt ub
  rcases endpointGap a lo hi h1 h2 h3 with h|h
  · exact h.trans_le (dom 0 ⟨le_rfl,zero_le_one⟩)
  exact h.trans_le (dom 1 ⟨zero_le_one,le_rfl⟩)

theorem witness : branch (-1/4) 0 = 4 := by
  norm_num [branch,numerator,denom]

end
end OAMD.Hankel

namespace OAMD.Hankel
noncomputable section

def jet (r : ℝ) (x y : ℂ) : ℂ :=
  let t := (r : ℂ)
  let b := (1-t^2)*x
  let c := (1-t^2)*((1-(‖x‖:ℂ)^2)*y-t*x^2)
  (2*t)*(4*t^3+10/3*t*b+2/3*c) - (3*t^2+b)^2

theorem jetBound (r : ℝ) (x y : ℂ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖jet r x y‖ ≤ 1 := by
  obtain ⟨rp,ru⟩ := hr
  have dr : 0 ≤ 1-r^2 := by nlinarith
  have dx : 0 ≤ 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  let A : ℝ := 2/3*r^2*(1-r^2)
  let B : ℝ := (1-r^2)*(1+r^2/3)
  let C : ℝ := 4/3*r*(1-r^2)*(1-‖x‖^2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have ident : jet r x y = -((r^4:ℝ):ℂ) + (A:ℂ)*x - (B:ℂ)*x^2 + (C:ℂ)*y := by
    unfold jet A B C
    dsimp
    push_cast
    ring
  rw [ident]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  have h : ‖-((r^4:ℝ):ℂ) + (A:ℂ)*x‖ ≤ r^4 + A*‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r^4), abs_of_nonneg ha]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hc]
  refine (add_le_add (add_le_add h le_rfl) (mul_le_of_le_one_right hc hy)).trans ?_
  have e : 0 ≤ B - 4/3*r*(1-r^2) := by
    unfold B
    nlinarith only [mul_nonneg dr (show 0 ≤ 1+r^2/3-4/3*r by nlinarith [sq_nonneg (1-r)])]
  have id : r^4 + A + B = 1 := by unfold A B; ring
  have d : C = 4/3*r*(1-r^2)*(1-‖x‖^2) := rfl
  nlinarith only [id, d, mul_nonneg e dx, mul_le_of_le_one_right ha hx]

theorem koebePositive (a p s : ℝ) (ha : a ∈ Set.Icc (-2:ℝ) 0)
    (hp : 0 < p) (hs : 0 < s) : 0 < (1+a/2)*p - a/2*s := by
  obtain ⟨l,u⟩ := ha
  rcases eq_or_lt_of_le u with h|h
  · subst a
    simpa using hp
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith) hs)
    (mul_nonneg (by linarith) hp.le))

theorem koebeValue : ‖(2:ℂ)*4-3^2‖ = 1 := by
  rw [show (2:ℂ)*4-3^2 = -1 by ring, norm_neg, norm_one]

theorem sharp (S : Set ℝ)
    (coeff : ∀ v ∈ S, ∃ (r : ℝ) (x y : ℂ), r ∈ Set.Icc (0:ℝ) 1 ∧
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ v = ‖jet r x y‖)
    (attained : ‖(2:ℂ)*4-3^2‖ ∈ S) : IsGreatest S 1 := by
  rw [koebeValue] at attained
  refine ⟨attained, ?_⟩
  intro v hv
  obtain ⟨r,x,y,hr,hx,hy,rfl⟩ := coeff v hv
  exact jetBound r x y hr hx hy

end
end OAMD.Hankel

open scoped ComplexConjugate Topology
open Filter Metric
namespace OAMD.Schur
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
theorem second {g h : ℂ → ℂ} (hg : disk g) (hh : disk h)
    (e : ∀ z ∈ U, D g z = h z * (1 - conj (g 0)*g z)) :
    D (D g) 0 = D h 0 * (1-conj (g 0)*g 0) - h 0 * conj (g 0) * D g 0 := by
  have eq : Set.EqOn (D (D g))
      (fun z => D h z * (1-conj (g 0)*g z) - h 0 * conj (g 0) * D g z) U := by
    refine extend (holo (holo hg.1)) (((holo hh.1).mul
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul hg.1))).sub
      ((differentiableOn_const _).mul (holo hg.1))) ?_
    intro z hz
    rw [peel,mul_sub,← mul_assoc,peel,mul_left_comm z (h 0 * conj (g 0)),peel,
        e z hz,e 0 origin]
    ring
  exact eq origin

theorem schur (w : ℂ → ℂ) (hw : disk w) (zero : w 0 = 0) :
    let a := D w 0
    let b := D (D w) 0
    let c := D (D (D w)) 0
    ‖a‖ ≤ 1 ∧ ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      b = (1 - (‖a‖:ℂ)^2)*x ∧
      c = (1 - (‖a‖:ℂ)^2)*((1-(‖x‖:ℂ)^2)*y - conj a*x^2) := by
  have hg := schwarz hw zero
  obtain ⟨h,hh,e⟩ := step hg
  obtain ⟨k,hk,d⟩ := step hh
  refine ⟨hg.2 0 origin, h 0, k 0, hh.2 0 origin, hk.2 0 origin, ?_, ?_⟩
  · rw [e 0 origin,Complex.conj_mul']
    ring
  · rw [second hg hh e,d 0 origin,e 0 origin,Complex.conj_mul',Complex.conj_mul']
    ring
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

theorem e3 {f : ℂ → ℂ} (n : ℂ) (hf : DifferentiableOn ℂ f U) :
    D (D (D (E n f))) 0 = (n+1+1+1)*D (D (D f)) 0 :=
  (dEq (dEq (eShift n hf)) origin).trans (e2 _ (holo hf))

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
theorem eqEuler {g w : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hw : disk w)
    (hw0 : w 0 = 0) (e : ∀ z ∈ U, E 0 g z = w z * E 2 g z) :
    Set.EqOn (D (E 0 g)) (fun z => D w z * E 2 g z) U := by
  apply extend (holo (eH 0 hg)) ((holo hw.1).mul (eH 2 hg))
  intro z hz
  rw [peel,e z hz,e0,zero_mul,sub_zero,Pi.mul_apply,← mul_assoc,peel,hw0,sub_zero]

theorem coefficients {g w : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hw : disk w) (hw0 : w 0 = 0) (e : ∀ z ∈ U, E 0 g z = w z * E 2 g z) :
    let a := D w 0
    let b := D (D w) 0
    let c := D (D (D w)) 0
    D g 0 = 2*a ∧ D (D g) 0 = 3*a^2+b ∧
      D (D (D g)) 0 = 4*a^3+10/3*a*b+2/3*c := by
  have h := eqEuler hg hw hw0 e
  have h₁ := h origin
  dsimp only at h₁
  have h₂ := (dEq h) origin
  have h₃ := (dEq (dEq h)) origin
  rw [e1 _ hg,e0,hg0] at h₁
  rw [e2 _ hg,prod (holo hw.1) (eH 2 hg) origin] at h₂
  dsimp only at h₂
  rw [e1 _ hg,e0,hg0] at h₂
  rw [e3 _ hg,prod2 (holo hw.1) (eH 2 hg),e2 _ hg,e1 _ hg,e0,hg0] at h₃
  have q : D g 0 = 2*D w 0 := by linear_combination h₁
  rw [q] at h₂ h₃
  have r : D (D g) 0 = 3*(D w 0)^2+D (D w) 0 := by linear_combination h₂ / 2
  rw [r] at h₃
  refine ⟨q,r,?_⟩
  linear_combination h₃ / 3
theorem complexBound (a x y : ℂ) (hu : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let b := (1-(‖a‖:ℂ)^2)*x
    let c := (1-(‖a‖:ℂ)^2)*((1-(‖x‖:ℂ)^2)*y-conj a*x^2)
    ‖(2*a)*(4*a^3+10/3*a*b+2/3*c) - (3*a^2+b)^2‖ ≤ 1 := by
  let r := ‖a‖
  have rp : 0 ≤ r := norm_nonneg _
  have ru : r ≤ 1 := hu
  have dr : 0 ≤ 1-r^2 := by nlinarith
  have dx : 0 ≤ 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  let A : ℝ := 2/3*(1-r^2)
  let B : ℝ := (1-r^2)*(1+r^2/3)
  let C : ℝ := 4/3*(1-r^2)*(1-‖x‖^2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  intro b c
  have eq : (2*a)*(4*a^3+10/3*a*b+2/3*c) - (3*a^2+b)^2 =
      -a^4 + (A:ℂ)*a^2*x - (B:ℂ)*x^2 + (C:ℂ)*a*y := by
    unfold b c A B C r
    push_cast
    linear_combination -4/3 * (1-(‖a‖:ℂ)^2) * x^2 * (Complex.mul_conj' a)
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  have e : 0 ≤ B - 4/3*(1-r^2)*r := by
    unfold B
    nlinarith only [mul_nonneg dr (show 0 ≤ 1+r^2/3-4/3*r by nlinarith [sq_nonneg (1-r)])]
  have id : r^4 + A*r^2 + B = 1 := by unfold A B; ring
  have d : C*r = 4/3*(1-r^2)*r*(1-‖x‖^2) := by unfold C; ring
  change r^4 + A*r^2*‖x‖ + B*‖x‖^2 + C*r*‖y‖ ≤ 1
  nlinarith only [id, d, mul_nonneg e dx, mul_le_of_le_one_right (mul_nonneg ha (sq_nonneg r)) hx,
    mul_le_of_le_one_right (mul_nonneg hc rp) hy]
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

theorem starlike (f P : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (hP : DifferentiableOn ℂ P U)
    (f0 : f 0 = 0) (f1 : deriv f 0 = 1) (p0 : P 0 = 1)
    (pos : ∀ z ∈ U, 0 < (P z).re)
    (eq : ∀ z ∈ U, z * deriv f z = f z * P z) :
    ‖D (D f) 0 * D (D (D (D f))) 0 - D (D (D f)) 0 ^ 2‖ ≤ 1 := by
  let w := fun z => (P z-1)/(P z+1)
  have hw : disk w :=
    ⟨(hP.sub_const _).div (hP.add_const _) (fun z hz => (cayley _ (pos z hz)).1),
      fun z hz => (cayley _ (pos z hz)).2⟩
  have hw0 : w 0 = 0 := by simp [w,p0]
  have g0 : D f 0 = 1 := by simpa only [D,dslope_same] using f1
  have rel : ∀ z ∈ U, E 0 (D f) z = w z * E 2 (D f) z := by
    intro z hz
    have h : E 1 (D f) z = D f z * P z := by
      by_cases hn : z = 0
      · rw [hn,e0,p0,one_mul,mul_one]
      apply mul_left_cancel₀ hn
      rw [← dEuler hf hz,eq z hz,← mul_assoc,peel,f0,sub_zero]
    unfold E at h ⊢
    unfold w
    have nd := (cayley _ (pos z hz)).1
    rw [div_mul_eq_mul_div,eq_div_iff nd]
    linear_combination 2*h
  obtain ⟨ha,x,y,hx,hy,hb,hc⟩ := schur w hw hw0
  obtain ⟨e2,e3,e4⟩ := coefficients (holo hf) g0 hw hw0 rel
  rw [e2,e3,e4,hb,hc]
  exact complexBound _ _ _ ha hx hy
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

def H (f : ℂ → ℂ) : ℝ := ‖D (D f) 0 * D (D (D (D f))) 0 - D (D (D f)) 0 ^ 2‖

theorem upper {a : ℝ} {f : ℂ → ℂ} (hc : Class a f) : H f ≤ 1 := by
  obtain ⟨P,hp,p0,pos,e⟩ := inclusion hc
  exact starlike f P hc.1 hp hc.2.1 hc.2.2.1 p0 pos e
def K (z : ℂ) := z/(1-z)^2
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

theorem kDer {z : ℂ} (hz : z ∈ U) : HasDerivAt K ((1+z)/(1-z)^3) z := by
  have hn := (den hz).1
  have h := (hasDerivAt_id' z).div (((hasDerivAt_id' z).const_sub 1).pow 2) (pow_ne_zero 2 hn)
  apply h.congr_deriv
  dsimp
  field_simp
  ring

theorem lDer {z : ℂ} (hz : z ∈ U) : HasDerivAt L (2/(1-z)^2) z := by
  have hn := (den hz).1
  have h := ((hasDerivAt_id' z).const_add 1).div ((hasDerivAt_id' z).const_sub 1) hn
  apply h.congr_deriv
  ring

theorem kH : DifferentiableOn ℂ K U :=
  fun _ hz => (kDer hz).differentiableAt.differentiableWithinAt

theorem lH : DifferentiableOn ℂ L U :=
  fun _ hz => (lDer hz).differentiableAt.differentiableWithinAt

theorem koebeEq (z : ℂ) (hz : z ∈ U) : z * deriv K z = K z * L z := by
  have hn := (den hz).1
  rw [(kDer hz).deriv,K,L]
  field_simp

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

theorem k0 : K 0 = 0 := by simp [K]
theorem k1 : deriv K 0 = 1 := by rw [(kDer origin).deriv]; norm_num

theorem koebe (a : ℝ) (ha : a ∈ Set.Icc (-2:ℝ) 0) : Class a K := by
  have dn : ∀ z ∈ U, deriv K z ≠ 0 := by
    intro z hz
    rw [(kDer hz).deriv]
    exact div_ne_zero (den hz).2 (pow_ne_zero _ (den hz).1)
  refine ⟨kH,k0,k1,dn,?_⟩
  intro z hz nz
  obtain ⟨n,m⟩ := den hz
  have kn : K z ≠ 0 := div_ne_zero nz (pow_ne_zero _ n)
  refine ⟨kn,?_⟩
  have id : z * deriv L z / L z = (L z - (L z)⁻¹) / 2 := by
    rw [(lDer hz).deriv,L]
    field_simp
    ring
  have pos := lPos z hz
  have ip : 0 < (L z)⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos pos (Complex.normSq_pos.mpr (div_ne_zero m n))
  rw [rewriteJ kH lH koebeEq hz nz (dn z hz) kn,id,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofNat_re,Complex.sub_re]
  obtain ⟨l,u⟩ := ha
  rcases u.eq_or_lt with rfl|h
  · simpa using pos
  nlinarith only [mul_nonneg (show 0 ≤ 2+a by linarith) pos.le,mul_neg_of_neg_of_pos h ip]

theorem value : H K = 1 := by
  have idd : disk (fun z => z) :=
    ⟨differentiableOn_id,fun _ hz => (mem_ball_zero_iff.mp hz).le⟩
  have rel : ∀ z ∈ U, E 0 (D K) z = z * E 2 (D K) z := by
    intro z hz
    have h : E 1 (D K) z = D K z * L z := by
      by_cases nz : z = 0
      · simp [nz,e0,L]
      apply mul_left_cancel₀ nz
      rw [← dEuler kH hz,koebeEq z hz,← mul_assoc,peel,k0,sub_zero]
    unfold E L at h
    rw [← mul_div_assoc,eq_div_iff (den hz).1] at h
    unfold E
    linear_combination h
  have g0 : D K 0 = 1 := by rw [D,dslope_same,k1]
  obtain ⟨q,r,s⟩ := coefficients (holo kH) g0 idd rfl rel
  have e : D (fun z => z) = fun _ => 1 := by
    funext z
    by_cases h : z = 0
    · rw [h,D,dslope_same,deriv_id'']
    apply mul_left_cancel₀ h
    rw [peel,sub_zero,mul_one]
  have c : D (fun _ => 1) = fun _ => 0 := by
    funext z
    by_cases h : z = 0
    · rw [h,D,dslope_same,deriv_const']
    apply mul_left_cancel₀ h
    rw [peel,sub_self,mul_zero]
  unfold H
  rw [q,r,s,e,c]
  have d : D (fun _ => 0) 0 = 0 := by simp [D]
  rw [d]
  norm_num

theorem sharpClass (a : ℝ) (ha : a ∈ Set.Icc (-2:ℝ) 0) :
    IsGreatest {v : ℝ | ∃ f : ℂ → ℂ, Class a f ∧ v = H f} 1 := by
  refine ⟨⟨K,koebe a ha,value.symm⟩,?_⟩
  rintro v ⟨f,h,rfl⟩
  exact upper h
theorem taylor {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : p.coeff n = D^[n] f 0 := by
  have e := (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at e
  exact e

theorem hankelTaylor {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) :
    H f = ‖p.coeff 2 * p.coeff 4 - p.coeff 3 ^ 2‖ := by
  rw [taylor hp,taylor hp,taylor hp]
  rfl

theorem mainResult (a : ℝ) (ha : a ∈ Set.Icc (-2:ℝ) 0) :
    IsGreatest {v : ℝ | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      Class a f ∧ HasFPowerSeriesAt f p 0 ∧
      v = ‖p.coeff 2 * p.coeff 4 - p.coeff 3 ^ 2‖} 1 := by
  obtain ⟨p,hp⟩ := (kH.analyticOnNhd isOpen_ball) 0 origin
  refine ⟨⟨K,p,koebe a ha,hp,value.symm.trans (hankelTaylor hp)⟩,?_⟩
  rintro v ⟨f,t,h,ht,rfl⟩
  rw [← hankelTaylor ht]
  exact upper h
def actual (a : ℝ) : Set ℝ :=
  {v | ∃ (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
    Class a f ∧ HasFPowerSeriesAt f p 0 ∧ v = ‖p.coeff 2*p.coeff 4-p.coeff 3^2‖}

def minus (a u : ℝ) : ℝ :=
  |(4*a*(7*a^3+24*a^2+15*a+2)*u^2-12*a*(a+1)^3*u-3*(a+1)^3*(3*a+1)) /
    OAMD.Hankel.denom a|

def proposed (a : ℝ) : ℝ :=
  max (sSup (OAMD.Hankel.branch a '' Set.Icc (0:ℝ) 1))
      (sSup (minus a '' Set.Icc (0:ℝ) 1))

theorem attained (a : ℝ) :
    IsGreatest (OAMD.Hankel.branch a '' Set.Icc (0:ℝ) 1)
      (sSup (OAMD.Hankel.branch a '' Set.Icc (0:ℝ) 1)) ∧
    IsGreatest (minus a '' Set.Icc (0:ℝ) 1) (sSup (minus a '' Set.Icc (0:ℝ) 1)) := by
  have n := Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have h : Continuous (OAMD.Hankel.branch a) := by
    unfold OAMD.Hankel.branch OAMD.Hankel.numerator
    exact (Continuous.div_const (by fun_prop) _).abs
  have m : Continuous (minus a) := by
    unfold minus
    exact (Continuous.div_const (by fun_prop) _).abs
  exact ⟨(isCompact_Icc.image h).isGreatest_sSup (n.image _),
         (isCompact_Icc.image m).isGreatest_sSup (n.image _)⟩

theorem gap (a : ℝ) (l : -2 < a) (u : a < 0) (h1 : a+1 ≠ 0)
    (h2 : 2*a+1 ≠ 0) (h3 : 3*a+1 ≠ 0) : sSup (actual a) < proposed a := by
  have h : IsGreatest (actual a) 1 := mainResult a ⟨l.le,u.le⟩
  apply OAMD.Hankel.strictObstruction a _ _ ⟨1,h.1⟩ (fun _ hv => h.2 hv) l u h1 h2 h3
  intro t ht
  exact ((attained a).1.2 (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)

theorem atZero (a : ℝ) : OAMD.Hankel.branch a 0 ≤ proposed a := by
  have mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  exact ((attained a).1.2 (Set.mem_image_of_mem _ mem)).trans (le_max_left _ _)

theorem exactSup (a : ℝ) (h : a ∈ Set.Icc (-2:ℝ) 0) : sSup (actual a) = 1 :=
  (mainResult a h).csSup_eq

theorem exampleGap : sSup (actual (-1/4)) = 1 ∧ 4 ≤ proposed (-1/4) := by
  have h := atZero (-1/4)
  rw [OAMD.Hankel.witness] at h
  exact ⟨exactSup _ (by constructor <;> norm_num),h⟩

theorem kInj : Set.InjOn K U := by
  intro z hz w hw e
  rw [K,K,div_eq_div_iff (pow_ne_zero _ (den hz).1) (pow_ne_zero _ (den hw).1)] at e
  have p : (z-w)*(1-z*w) = 0 := by linear_combination e
  have hn : z*w ∈ U := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hw).le).trans_lt
      (mem_ball_zero_iff.mp hz)
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (den hn).1)
end
end OAMD.Schur

namespace OAMD.Lift
open OAMD.Schur
noncomputable section

def coeff (t : ℝ) (a b c : ℂ) :=
  (Outer.K t:ℂ)*a^4+(Outer.B t:ℂ)*a^2*b+(Outer.L t:ℂ)*a*c-(Outer.C t:ℂ)*b^2

theorem phase (a : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ a = z*(‖a‖:ℂ) := by
  by_cases ha : a = 0
  · exact ⟨1,norm_one,by simp [ha]⟩
  have hp := norm_pos_iff.mpr ha
  refine ⟨a/(‖a‖:ℂ), ?_, ?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem reduce (t : ℝ) (ht : 1 ≤ t) (a x y : ℂ)
    (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖coeff t a ((1-(‖a‖:ℂ)^2)*x)
      ((1-(‖a‖:ℂ)^2)*((1-(‖x‖:ℂ)^2)*y-conj a*x^2))‖ ≤ Outer.M t (Outer.opt t) := by
  obtain ⟨z,hz,h⟩ := phase a
  let X := x/z^2
  let Y := y/z^3
  have nx : ‖X‖ = ‖x‖ := by simp [X,norm_pow,hz]
  have ny : ‖Y‖ = ‖y‖ := by simp [Y,norm_pow,hz]
  have zn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have xeq : x = X*z^2 := (div_mul_cancel₀ _ (pow_ne_zero _ zn)).symm
  have yeq : y = Y*z^3 := (div_mul_cancel₀ _ (pow_ne_zero _ zn)).symm
  have up := Joint.bound ht (norm_nonneg a) ha X Y (nx.trans_le hx) (ny.trans_le hy)
  have eq : coeff t a ((1-(‖a‖:ℂ)^2)*x)
      ((1-(‖a‖:ℂ)^2)*((1-(‖x‖:ℂ)^2)*y-conj a*x^2)) =
      z^4 * Joint.jet t ‖a‖ X Y := by
    unfold coeff Joint.jet Disk.Q Joint.A Joint.W Joint.J Joint.E Joint.T
    rw [← nx]
    generalize hr : ‖a‖ = r at h ⊢
    have unit : z*conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
    rw [h,xeq,yeq,map_mul,Complex.conj_ofReal]
    push_cast
    linear_combination -(Outer.L t:ℂ)*(1-(r:ℂ)^2)*(r:ℂ)^2*X^2*z^4 * unit
  rw [eq,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact up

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

theorem prod3 {v h : ℂ → ℂ} (hv : DifferentiableOn ℂ v U) (hh : DifferentiableOn ℂ h U) :
    D (D (D (fun z => v z*h z))) 0 = D (D (D v)) 0*h 0 + D (D v) 0*D h 0 +
      D v 0*D (D h) 0 + v 0*D (D (D h)) 0 := by
  rw [dEq (dEq (prod hv hh)) origin,
    dEq (linear (fun z => D v z*h z) _ _ ((holo hv).mul hh) (holo hh)) origin,
    linear (D (fun z => D v z*h z)) _ _ (holo ((holo hv).mul hh)) (holo (holo hh)) origin]
  dsimp only
  rw [prod2 (holo hv) hh]

theorem expand {v h : ℂ → ℂ} (hv : DifferentiableOn ℂ v U) (hh : DifferentiableOn ℂ h U)
    (v0 : v 0 = 1) (h0 : h 0 = 1) (eq : Set.EqOn (E 1 v) (fun z => v z*h z) U) :
    D v 0 = D h 0 ∧ 2*D (D v) 0 = D (D h) 0 + D h 0^2 ∧
    3*D (D (D v)) 0 = D (D (D h)) 0+D h 0*D (D h) 0+D h 0*D (D v) 0 := by
  have h1 := dEq eq origin
  have h2 := dEq (dEq eq) origin
  have h3 := dEq (dEq (dEq eq)) origin
  rw [e1 _ hv, prod hv hh origin] at h1
  dsimp only at h1
  rw [v0,h0] at h1
  rw [e2 _ hv, prod2 hv hh,v0,h0] at h2
  rw [e3 _ hv, prod3 hv hh,v0,h0] at h3
  have b : D v 0 = D h 0 := by linear_combination h1
  rw [b] at h2 h3
  exact ⟨b,by linear_combination h2,by linear_combination h3⟩

theorem inverseCayley {F w : ℂ → ℂ} (hf : DifferentiableOn ℂ F U) (hw : disk w)
    (f0 : F 0 = 1) (w0 : w 0 = 0) (eq : ∀ z ∈ U, F z-1 = w z*(F z+1)) :
    let a := D w 0
    let b := D (D w) 0
    let c := D (D (D w)) 0
    D F 0 = 2*a ∧ D (D F) 0 = 2*(a^2+b) ∧
    D (D (D F)) 0 = 2*(a^3+2*a*b+c) := by
  let R := fun z => F z+1
  have hr : DifferentiableOn ℂ R U := hf.add_const _
  have dR : Set.EqOn (D R) (D F) U := by
    apply extend (holo hr) (holo hf)
    intro z _
    rw [peel,peel]
    unfold R
    ring
  have rel : Set.EqOn (D F) (fun z => D w z*R z) U := by
    apply extend (holo hf) ((holo hw.1).mul hr)
    intro z hz
    rw [peel,Pi.mul_apply,← mul_assoc,peel,w0,sub_zero,f0]
    exact eq z hz
  have q1 := rel origin
  have q2 := dEq rel origin
  have q3 := dEq (dEq rel) origin
  have r0 : R 0 = 2 := by unfold R; rw [f0]; norm_num
  dsimp only at q1
  rw [r0] at q1
  rw [prod (holo hw.1) hr origin] at q2
  dsimp only at q2
  rw [r0,dR origin,q1] at q2
  rw [prod2 (holo hw.1) hr,r0,dR origin,dEq dR origin,q2,q1] at q3
  exact ⟨by linear_combination q1,by linear_combination q2,by linear_combination q3⟩


theorem recurrence {P F : ℂ → ℂ} (a : ℂ)
    (hp : DifferentiableOn ℂ P U) (hf : DifferentiableOn ℂ F U)
    (p0 : P 0 = 1) (f0 : F 0 = 1)
    (eq : Set.EqOn (fun z => F z*P z) (fun z => P z*P z+a*E 0 P z) U) :
    let p := D P 0
    let q := D (D P) 0
    let h := D (D (D P)) 0
    (1+a)*p = D F 0 ∧
    (1+2*a)*q = D (D F) 0 + a*p^2 ∧
    (1+3*a)*h = D (D (D F)) 0+a*(3*p*q-p^3) := by
  have hp2 : DifferentiableOn ℂ (fun z => P z*P z) U := hp.mul hp
  have el := eH 0 hp
  have l1 := linear (fun z => P z*P z) _ a hp2 el
  have l2 := linear (D (fun z => P z*P z)) _ a (holo hp2) (holo el)
  have l3 := linear (D (D (fun z => P z*P z))) _ a (holo (holo hp2)) (holo (holo el))
  have q1 := dEq eq origin
  have q2 := dEq (dEq eq) origin
  have q3 := dEq (dEq (dEq eq)) origin
  rw [prod hf hp origin,l1 origin] at q1
  rw [prod2 hf hp,dEq l1 origin,l2 origin] at q2
  rw [prod3 hf hp,dEq (dEq l1) origin,dEq l2 origin,l3 origin] at q3
  dsimp only at q1 q2 q3
  rw [prod hp hp origin, e1 _ hp] at q1
  dsimp only at q1
  rw [p0,f0] at q1
  rw [prod2 hp hp,e2 _ hp,p0,f0] at q2
  rw [prod3 hp hp,e3 _ hp,p0,f0] at q3
  have h1 : (1+a)*D P 0 = D F 0 := by linear_combination -q1
  rw [← h1] at q2 q3
  have h2 : (1+2*a)*D (D P) 0 = D (D F) 0+a*D P 0^2 := by linear_combination -q2
  rw [show D (D F) 0 = (1+2*a)*D (D P) 0-a*D P 0^2 by linear_combination -h2] at q3
  exact ⟨h1,h2,by linear_combination -q3⟩

theorem eliminate (t : ℝ) (ht : 1 ≤ t) (p q h m n a b c : ℂ)
    (h1 : (1+↑(-1-t:ℝ))*p = 2*a)
    (h2 : (1+2*↑(-1-t:ℝ))*q = 2*(a^2+b)+↑(-1-t:ℝ)*p^2)
    (h3 : (1+3*↑(-1-t:ℝ))*h = 2*(a^3+2*a*b+c)+↑(-1-t:ℝ)*(3*p*q-p^3))
    (hm : 2*m=q+p^2) (hn : 3*n=h+p*q+p*m) :
    (Outer.D t:ℂ)*(p*n-m^2) = coeff t a b c := by
  have tp : 0 < t := by linarith
  have tn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tp.ne'
  have t2 : 2*(t:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*t+1 ≠ 0 by positivity)
  have t3 : 3*(t:ℂ)+2 ≠ 0 := by exact_mod_cast (show 3*t+2 ≠ 0 by positivity)
  push_cast at h1 h2 h3
  have p1 : p = -(2*a)/(t:ℂ) := by
    rw [eq_div_iff tn]
    linear_combination -h1
  have p2 : q = -(2*(a^2+b)+(-1-(t:ℂ))*p^2)/(2*(t:ℂ)+1) := by
    rw [eq_div_iff t2]
    linear_combination -h2
  have p3 : h = -(2*(a^3+2*a*b+c)+(-1-(t:ℂ))*(3*p*q-p^3))/(3*(t:ℂ)+2) := by
    rw [eq_div_iff t3]
    linear_combination -h3
  have m1 : m = (q+p^2)/2 := by linear_combination hm / 2
  have n1 : n = (h+p*q+p*m)/3 := by linear_combination hn / 3
  have split : p*n-m^2 = p*h/3-q^2/4-p^4/12 := by rw [n1,m1]; ring
  rw [split,p3,p2,p1]
  unfold coeff Outer.D Outer.K Outer.C Outer.B Outer.L
  push_cast
  generalize ht2 : 2*(t:ℂ)+1 = s at t2 ⊢
  field_simp
  rw [← ht2]
  ring


theorem data {a : ℝ} {f : ℂ → ℂ} (hc : Class a f) :
    ∃ P F w : ℂ → ℂ, DifferentiableOn ℂ P U ∧ DifferentiableOn ℂ F U ∧ disk w ∧
      P 0 = 1 ∧ F 0 = 1 ∧ w 0 = 0 ∧
      Set.EqOn (E 1 (D f)) (fun z => D f z*P z) U ∧
      Set.EqOn (fun z => F z*P z) (fun z => P z*P z+(a:ℂ)*E 0 P z) U ∧
      (∀ z ∈ U, F z-1 = w z*(F z+1)) ∧
      (∀ z ∈ U, z ≠ 0 → F z = J a f z) := by
  obtain ⟨P,hp,p0,pos,eq⟩ := inclusion hc
  obtain ⟨hf,f0,f1,dn,valid⟩ := hc
  have pn : ∀ z ∈ U, P z ≠ 0 := by
    intro z hz h
    have bad := pos z hz
    simp [h] at bad
  let F := fun z => P z+(a:ℂ)*(E 0 P z/P z)
  have hF : DifferentiableOn ℂ F U :=
    hp.add ((differentiableOn_const _).mul ((eH 0 hp).div hp pn))
  have F0 : F 0 = 1 := by simp [F,e0,p0]
  have eqJ : ∀ z ∈ U, z ≠ 0 → F z = J a f z := by
    intro z hz nz
    rw [rewriteJ hf hp eq hz nz (dn z hz) (valid z hz nz).1]
    simp [F,E]
  have posF : ∀ z ∈ U, 0 < (F z).re := by
    intro z hz
    by_cases nz : z = 0
    · simp [nz,F0]
    rw [eqJ z hz nz]
    exact (valid z hz nz).2
  let w := fun z => (F z-1)/(F z+1)
  have hw : disk w :=
    ⟨(hF.sub_const _).div (hF.add_const _) (fun z hz => (cayley _ (posF z hz)).1),
      fun z hz => (cayley _ (posF z hz)).2⟩
  refine ⟨P,F,w,hp,hF,hw,p0,F0,by simp [w,F0],?_,?_,?_,eqJ⟩
  · intro z hz
    change E 1 (D f) z = D f z * P z
    by_cases hn : z = 0
    · rw [hn,e0,p0,one_mul,mul_one]
    apply mul_left_cancel₀ hn
    rw [← dEuler hf hz,eq z hz,← mul_assoc,peel,f0,sub_zero]
  · intro z hz
    change (P z+(a:ℂ)*(E 0 P z/P z))*P z = P z*P z+(a:ℂ)*E 0 P z
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (pn z hz)]
  intro z hz
  exact (div_mul_cancel₀ _ (cayley _ (posF z hz)).1).symm

theorem identity {t : ℝ} (ht : 1 ≤ t) {f : ℂ → ℂ} (hc : Class (-1-t) f) :
    ∃ w : ℂ → ℂ, disk w ∧ w 0 = 0 ∧
    (∀ z ∈ U, z ≠ 0 → w z = (J (-1-t) f z-1)/(J (-1-t) f z+1)) ∧
    (Outer.D t:ℂ)*(D (D f) 0*D (D (D (D f))) 0-D (D (D f)) 0^2) =
      coeff t (D w 0) (D (D w) 0) (D (D (D w)) 0) := by
  obtain ⟨P,F,w,hp,hF,hw,p0,F0,w0,e1,e2,e3,eqJ⟩ := data hc
  have g0 : D f 0 = 1 := by rw [D,dslope_same,hc.2.2.1]
  obtain ⟨q,m,n⟩ := expand (holo hc.1) hp g0 p0 e1
  obtain ⟨h1,h2,h3⟩ := recurrence _ hp hF p0 F0 e2
  obtain ⟨c1,c2,c3⟩ := inverseCayley hF hw F0 w0 e3
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  refine ⟨w,hw,w0,?_,?_⟩
  · intro z hz nz
    rw [← eqJ z hz nz]
    have h : F z+1 ≠ 0 := by
      apply (cayley _ _).1
      rw [eqJ z hz nz]
      exact (hc.2.2.2.2 z hz nz).2
    exact (eq_div_iff h).mpr (e3 z hz).symm
  rw [q]
  exact eliminate t ht _ _ _ _ _ _ _ _ h1 h2 h3 m n

theorem upper {t : ℝ} (ht : 1 ≤ t) {f : ℂ → ℂ} (hc : Class (-1-t) f) :
    H f ≤ Outer.M t (Outer.opt t)/Outer.D t := by
  obtain ⟨w,hw,w0,_,eq⟩ := identity ht hc
  obtain ⟨ha,x,y,hx,hy,hb,hd⟩ := schur w hw w0
  rw [hb,hd] at eq
  have dp := (Outer.denominator t ht).2
  apply (le_div_iff₀ dp).mpr
  unfold H
  rw [mul_comm,← abs_of_pos dp,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,eq]
  exact reduce t ht _ _ _ ha hx hy

theorem taylorUpper (t : ℝ) (ht : 1 ≤ t) (f : ℂ → ℂ) (hc : Class (-1-t) f)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : HasFPowerSeriesAt f p 0) :
    ‖p.coeff 2*p.coeff 4-p.coeff 3^2‖ ≤ Outer.M t (Outer.opt t)/Outer.D t := by
  rw [← hankelTaylor hp]
  exact upper ht hc

theorem nonempty (a : ℝ) : Class a (fun z => z) := by
  refine ⟨differentiableOn_id, rfl, by simp, by simp, ?_⟩
  intro z _ nz
  refine ⟨nz, ?_⟩
  simp [J,div_self nz]

end
end OAMD.Lift
namespace OAMD.Inverse
open OAMD.Schur
noncomputable section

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


theorem reconstruct {F Q : ℂ → ℂ} {t : ℝ} (ht : 1 < t)
    (hq : DifferentiableOn ℂ Q U) (q0 : Q 0 = 1)
    (pos : ∀ z ∈ U, 0 < (Q z).re)
    (eq : ∀ z ∈ U, z*deriv Q z = (↑(1/(1+t):ℝ):ℂ)*(F z*Q z-1))
    (fp : ∀ z ∈ U, 0 < (F z).re) :
    ∃ f : ℂ → ℂ, Class (-1-t) f ∧ ∀ z ∈ U, z ≠ 0 → J (-1-t) f z = F z := by
  have nq : ∀ z ∈ U, Q z ≠ 0 := by
    intro z hz h
    have hp := pos z hz
    simp [h] at hp
  let P := fun z => (Q z)⁻¹
  have hP : DifferentiableOn ℂ P U := hq.inv nq
  have p0 : P 0 = 1 := by simp [P,q0]
  obtain ⟨B,hB,b0,db⟩ := primitive hP p0 1
  let f := fun z => z*Complex.exp (B z)
  have hf : DifferentiableOn ℂ f U := differentiableOn_id.mul hB.cexp
  have nz : ∀ z ∈ U, z ≠ 0 → f z ≠ 0 :=
    fun z _ hn => mul_ne_zero hn (Complex.exp_ne_zero _)
  have df : ∀ z ∈ U, deriv f z = Complex.exp (B z)*P z := by
    intro z hz
    have h := ((hasDerivAt_id' z).mul
      (hB.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv
    have d := db z hz
    rw [Complex.ofReal_one,one_mul] at d
    exact h.trans (by linear_combination Complex.exp (B z)*d)
  have dn : ∀ z ∈ U, deriv f z ≠ 0 :=
    fun z hz => (df z hz).symm ▸ mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (nq z hz))
  have rel : ∀ z ∈ U, z*deriv f z = f z*P z := by
    intro z hz
    rw [df z hz,← mul_assoc]
  have matchF : ∀ z ∈ U, z ≠ 0 → J (-1-t) f z = F z := by
    intro z hz hn
    rw [rewriteJ hf hP rel hz hn (dn z hz) (nz z hz hn)]
    have he := ((hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.inv (nq z hz)).deriv
    have pq : deriv P z = -deriv Q z/Q z^2 := he
    rw [pq]
    unfold P
    push_cast
    have qn := nq z hz
    have tn : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (show 1+t ≠ 0 by linarith)
    have hh := eq z hz
    push_cast at hh
    have rr : (1+(t:ℂ))*(z*deriv Q z) = F z*Q z-1 := by
      rw [hh]
      field_simp
    field_simp
    linear_combination rr
  refine ⟨f,⟨hf,by simp [f],by rw [df 0 origin,b0,p0]; simp,dn,?_⟩,matchF⟩
  intro z hz hn
  exact ⟨nz z hz hn,by rw [matchF z hz hn]; exact fp z hz⟩

theorem realize (t : ℝ) (ht : 1 < t) (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F U)
    (f0 : F 0 = 1) (fp : ∀ z ∈ U, 0 < (F z).re) :
    ∃ f : ℂ → ℂ, Class (-1-t) f ∧ ∀ z ∈ U, z ≠ 0 → J (-1-t) f z = F z := by
  have tp : 0 < 1+t := by linarith
  have hb : 0 < 1/(1+t) := by positivity
  have hu : 1/(1+t) < 1/2 := by rw [div_lt_div_iff₀ tp (by norm_num)]; linarith
  obtain ⟨Q,hq,q0,eq⟩ := equation hf f0 hb hu
  exact reconstruct ht hq q0 (positive hb hu hq q0 eq fp) eq fp

end
end OAMD.Inverse

namespace OAMD.Complete
open OAMD.Schur
noncomputable section

def G (r : ℝ) (z : ℂ) := ((r:ℂ)-z)/(1-(r:ℂ)*z)
def W (r : ℝ) (z : ℂ) := z*G r z

variable {r t : ℝ}

theorem good (hr : 0 ≤ r) (hs : r ≤ 1) (z : ℂ) (hz : z ∈ U) :
    1-(r:ℂ)*z ≠ 0 ∧ ‖G r z‖ ≤ 1 := by
  have ri : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have zi := mem_ball_zero_iff.mp hz
  have inz : (r:ℂ)*z ∈ U := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,ri]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt zi
  have nz := (den inz).1
  refine ⟨nz,?_⟩
  unfold G
  rw [norm_div,div_le_one (norm_pos_iff.mpr nz),norm_sub_rev]
  have eq := diskIdentity (r:ℂ) z
  rw [Complex.conj_ofReal,ri] at eq
  have hh : 0 ≤ (1-r^2)*(1-‖z‖^2) :=
    mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])
  nlinarith only [hh,eq,norm_nonneg (1-(r:ℂ)*z),norm_nonneg (z-(r:ℂ))]

theorem denomH (r : ℝ) : DifferentiableOn ℂ (fun z => 1-(r:ℂ)*z) U := by
  fun_prop

theorem maps (hr : 0 ≤ r) (hs : r ≤ 1) :
    DifferentiableOn ℂ (G r) U ∧ DifferentiableOn ℂ (W r) U ∧ Set.MapsTo (W r) U U := by
  have top : DifferentiableOn ℂ (fun z => (r:ℂ)-z) U := by fun_prop
  have hg : DifferentiableOn ℂ (G r) U :=
    top.div (denomH r) (fun z hz => (good hr hs z hz).1)
  refine ⟨hg,differentiableOn_id.mul hg,?_⟩
  intro z hz
  apply mem_ball_zero_iff.mpr
  rw [W,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z) (good hr hs z hz).2).trans_lt
    (mem_ball_zero_iff.mp hz)

theorem jets (hr : 0 ≤ r) (hs : r ≤ 1) :
    D (W r) 0 = (r:ℂ) ∧ D (D (W r)) 0 = (r:ℂ)^2-1 ∧
    D (D (D (W r))) 0 = (r:ℂ)*((r:ℂ)^2-1) := by
  obtain ⟨hg,hw,_⟩ := maps hr hs
  have w0 : W r 0 = 0 := by simp [W]
  have g0 : G r 0 = (r:ℂ) := by simp [G]
  have e : Set.EqOn (D (W r)) (G r) U := by
    apply extend (holo hw) hg
    intro z _
    rw [peel,w0,sub_zero]
    rfl
  let b : ℂ := (r:ℂ)^2-1
  let S := fun z : ℂ => b/(1-(r:ℂ)*z)
  have sh : DifferentiableOn ℂ S U :=
    (differentiableOn_const b).div (denomH r) (fun z hz => (good hr hs z hz).1)
  have se : Set.EqOn (D (G r)) S U := by
    apply extend (holo hg) sh
    intro z hz
    have hn := (good hr hs z hz).1
    rw [peel,g0]
    unfold G S b
    field_simp
    ring
  have s0 : S 0 = b := by simp [S]
  have sd : Set.EqOn (D S) (fun z => (r:ℂ)*S z) U := by
    apply extend (holo sh) ((differentiableOn_const _).mul sh)
    intro z hz
    have hn := (good hr hs z hz).1
    rw [peel,s0,Pi.mul_apply]
    unfold S
    field_simp
    ring
  rw [e origin,dEq e origin,dEq (dEq e) origin,se origin,dEq se origin,sd origin]
  simp [s0,g0,b]


theorem obtainMap (ht : 1 < t) (hr : 0 ≤ r) (hs : r ≤ 1) :
    ∃ f : ℂ → ℂ, Class (-1-t) f ∧
      (Outer.D t:ℂ)*(D (D f) 0*D (D (D (D f))) 0-D (D (D f)) 0^2) =
        Joint.jet t r (-1) 0 := by
  obtain ⟨_,hw,sub⟩ := maps hr hs
  have hf : DifferentiableOn ℂ (L ∘ W r) U := lH.comp hw sub
  have hf0 : (L ∘ W r) 0 = 1 := by simp [L,W]
  obtain ⟨f,hc,he⟩ := Inverse.realize t ht _ hf hf0 (fun z hz => lPos _ (sub hz))
  obtain ⟨w,hg,w0,hj,eq⟩ := Lift.identity ht.le hc
  have agree : Set.EqOn w (W r) U := by
    intro z hz
    by_cases h : z = 0
    · simp [h,w0,W]
    rw [hj z hz h,he z hz h,Function.comp_apply]
    have nz := (den (sub hz)).1
    have nl := (cayley _ (lPos _ (sub hz))).1
    rw [div_eq_iff nl]
    unfold L
    field_simp
    ring
  obtain ⟨j1,j2,j3⟩ := jets hr hs
  rw [dEq agree origin,dEq (dEq agree) origin,dEq (dEq (dEq agree)) origin,j1,j2,j3] at eq
  refine ⟨f,hc,eq.trans ?_⟩
  unfold Lift.coeff Joint.jet Disk.Q Joint.A Joint.W Joint.E Joint.J Joint.T
  push_cast
  ring

theorem witness (ht : 1 < t) :
    Outer.M t (Outer.opt t)/Outer.D t ∈ actual (-1-t) := by
  obtain ⟨rp,ru,re⟩ := Joint.attained ht.le
  obtain ⟨f,hc,eq⟩ := obtainMap ht rp ru
  obtain ⟨p,hp⟩ := hc.1.analyticOnNhd isOpen_ball 0 origin
  refine ⟨f,p,hc,hp,?_⟩
  rw [← hankelTaylor hp]
  have dp := (Outer.denominator t ht.le).2
  have qe := congrArg (fun x : ℂ => ‖x‖) eq
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp,re] at qe
  exact (div_eq_iff dp.ne').mpr (by unfold H; rw [mul_comm]; exact qe.symm)

theorem sharp (t : ℝ) (ht : 1 ≤ t) :
    IsGreatest (actual (-1-t)) (Outer.M t (Outer.opt t)/Outer.D t) := by
  rcases eq_or_lt_of_le ht with he|hi
  · subst t
    rw [Outer.examples.2.1]
    exact mainResult (-1-1) (by constructor <;> norm_num)
  refine ⟨witness hi,?_⟩
  rintro u ⟨f,p,hc,hp,rfl⟩
  exact Lift.taylorUpper t ht f hc p hp

theorem allNegative (a : ℝ) (ha : a ≤ 0) :
    IsGreatest (actual a) (if -2 ≤ a then 1 else
      Outer.M (-1-a) (Outer.opt (-1-a))/Outer.D (-1-a)) := by
  split
  next lo => exact mainResult a ⟨lo,ha⟩
  next lo =>
    have h := sharp (-1-a) (by linarith)
    rwa [show -1-(-1-a) = a by ring] at h


end
end OAMD.Complete
