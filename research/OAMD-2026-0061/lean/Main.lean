import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue


/-!
# Polyak's heavy ball from rest in one dimension: all starts away from the minimiser can fail

With `q = (√L - √μ)/(√L + √μ)` and `h x = (1 + q²) x - γ f' x` the method reads
`x (n+2) = h (x (n+1)) - q² x n`, and `f` is in the class iff `h` has slopes in `[-2q, 2q]`.

* `far_starts_fail`: for `L/μ ≥ 9 + 4√5` and `δ > 0` one `f` with minimiser `0` fails from all rest starts `|c| ≥ δ`.
* `every_start`: for `L/μ ≥ 73.004…` one `f` made of two parabolas fails from all rest starts `c ≠ 0`;
  strictly above this number these runs are unbounded.
* `runs_bounded`: for `L/μ ≤ 9 + 4√5` every run is bounded.
-/

open Filter Topology Set

namespace OAMD.HeavyBallFarStarts
noncomputable section

/-! ### Piecewise linear functions with three kinks -/

/-- The part of `x` below `a`. -/
def lo (a x : ℝ) : ℝ := min x a - a
/-- The part of `x` between `a` and `b`. -/
def mid (a b x : ℝ) : ℝ := max (min x b) a - a
/-- The part of `x` above `b`. -/
def hi (b x : ℝ) : ℝ := max x b - b

lemma lo_mono (a : ℝ) {x y : ℝ} (h : x ≤ y) : lo a x ≤ lo a y := by
  unfold lo; have := min_le_min_right a h; linarith
lemma mid_mono (a b : ℝ) {x y : ℝ} (h : x ≤ y) : mid a b x ≤ mid a b y := by
  unfold mid; have := max_le_max_right a (min_le_min_right b h); linarith
lemma hi_mono (b : ℝ) {x y : ℝ} (h : x ≤ y) : hi b x ≤ hi b y := by
  unfold hi; have := max_le_max_right b h; linarith

lemma lo_of_le {a x : ℝ} (h : x ≤ a) : lo a x = x - a := by simp [lo, h]
lemma lo_of_ge {a x : ℝ} (h : a ≤ x) : lo a x = 0 := by simp [lo, h]
lemma mid_of_le {a b x : ℝ} (h : x ≤ a) : mid a b x = 0 := by
  simp [mid, h]
lemma mid_of_mem {a b x : ℝ} (h : a ≤ x) (h' : x ≤ b) : mid a b x = x - a := by
  simp [mid, h, h']
lemma mid_of_ge {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : mid a b x = b - a := by
  simp [mid, h, hab]
lemma hi_of_le {b x : ℝ} (h : x ≤ b) : hi b x = 0 := by simp [hi, h]
lemma hi_of_ge {b x : ℝ} (h : b ≤ x) : hi b x = x - b := by simp [hi, h]

lemma parts_sum {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (x : ℝ) :
    lo a x + mid a b x + mid b c x + hi c x = x - a := by
  rcases le_total x a with h | h
  · rw [lo_of_le h, mid_of_le h, mid_of_le (by linarith), hi_of_le (by linarith)]; ring
  rcases le_total x b with h' | h'
  · rw [lo_of_ge h, mid_of_mem h h', mid_of_le h', hi_of_le (by linarith)]; ring
  rcases le_total x c with h'' | h''
  · rw [lo_of_ge h, mid_of_ge h1 h', mid_of_mem h' h'', hi_of_le h'']; ring
  · rw [lo_of_ge h, mid_of_ge h1 h', mid_of_ge h2 h'', hi_of_ge h'']; ring

/-- Piecewise linear, value `v` at `a`, slopes `s₀,…,s₃` on the four pieces cut by `a ≤ b ≤ c`. -/
def pl (a b c v s0 s1 s2 s3 x : ℝ) : ℝ :=
  v + s0 * lo a x + s1 * mid a b x + s2 * mid b c x + s3 * hi c x

lemma smul_bound {K s u : ℝ} (hs : |s| ≤ K) (hu : 0 ≤ u) : |s * u| ≤ K * u := by
  rw [abs_mul, abs_of_nonneg hu]; exact mul_le_mul_of_nonneg_right hs hu

lemma pl_lip {a b c v s0 s1 s2 s3 K : ℝ} (h1 : a ≤ b) (h2 : b ≤ c)
    (k0 : |s0| ≤ K) (k1 : |s1| ≤ K) (k2 : |s2| ≤ K) (k3 : |s3| ≤ K) (x y : ℝ) :
    |pl a b c v s0 s1 s2 s3 x - pl a b c v s0 s1 s2 s3 y| ≤ K * |x - y| := by
  wlog hxy : y ≤ x with H
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact H h1 h2 k0 k1 k2 k3 y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)]
  have e0 := abs_le.1 (smul_bound k0 (sub_nonneg.2 (lo_mono a hxy)))
  have e1 := abs_le.1 (smul_bound k1 (sub_nonneg.2 (mid_mono a b hxy)))
  have e2 := abs_le.1 (smul_bound k2 (sub_nonneg.2 (mid_mono b c hxy)))
  have e3 := abs_le.1 (smul_bound k3 (sub_nonneg.2 (hi_mono c hxy)))
  have sx := parts_sum h1 h2 x
  have sy := parts_sum h1 h2 y
  have key : K * (x - y) = K * (lo a x - lo a y) + K * (mid a b x - mid a b y)
      + K * (mid b c x - mid b c y) + K * (hi c x - hi c y) := by
    have : x - y = (lo a x - lo a y) + (mid a b x - mid a b y) + (mid b c x - mid b c y)
      + (hi c x - hi c y) := by linarith
    rw [this]; ring
  have dif : pl a b c v s0 s1 s2 s3 x - pl a b c v s0 s1 s2 s3 y
      = s0 * (lo a x - lo a y) + s1 * (mid a b x - mid a b y) + s2 * (mid b c x - mid b c y)
      + s3 * (hi c x - hi c y) := by
    unfold pl; ring
  rw [dif, key, abs_le]
  constructor
  · linarith [e0.1, e1.1, e2.1, e3.1]
  · linarith [e0.2, e1.2, e2.2, e3.2]

/-! ### The function with a half-line of failing starts -/

/-- The slope of `h4` between its last two kinks. -/
def sl (q : ℝ) : ℝ := -((1 + 2 * q - q ^ 2 + q ^ 4) / (q * (q + 2)))

/-- Four pieces with slopes `-q/2, 2q, sl q, -2q` and kinks at `-d, 0, R`, where `d = 1-q²`, `R = q(q+2)`. -/
def h4 (q : ℝ) : ℝ → ℝ :=
  pl (-(1 - q ^ 2)) 0 (q * (q + 2)) (q ^ 2 * (q * (q + 2))) (-(q / 2)) (2 * q) (sl q) (-(2 * q))

lemma sl_bound {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) : |sl q| ≤ 2 * q := by
  have R0 : 0 < q * (q + 2) := by positivity
  have hn : 0 < 1 + 2 * q - q ^ 2 + q ^ 4 := by nlinarith [pow_pos h0 4]
  rw [sl, abs_neg, abs_div, abs_of_pos R0, abs_of_pos hn, div_le_iff₀ R0]
  have : 0 ≤ (q ^ 2 + q - 1) * (1 + 3 * q - q ^ 2) := by
    apply mul_nonneg <;> nlinarith
  nlinarith

lemma h4_lip {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) (x y : ℝ) :
    |h4 q x - h4 q y| ≤ 2 * q * |x - y| := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  refine pl_lip (by linarith) R0.le ?_ ?_ (sl_bound h0 h1 hq) ?_ x y
  · rw [abs_neg, abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]
  · rw [abs_neg, abs_of_pos (by linarith)]

lemma h4_left {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) (h : x ≤ -(1 - q ^ 2)) :
    h4 q x = q ^ 2 * (q * (q + 2)) - q / 2 * (x + (1 - q ^ 2)) := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  rw [h4, pl, lo_of_le h, mid_of_le h, mid_of_le (by linarith), hi_of_le (by linarith)]; ring

lemma h4_right {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) (h : q * (q + 2) ≤ x) :
    h4 q x = -(1 - q ^ 2) - 2 * q * (x - q * (q + 2)) := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  rw [h4, pl, lo_of_ge (by linarith), mid_of_ge (by linarith) (by linarith), mid_of_ge R0.le h,
    hi_of_ge h, sub_zero, sl, neg_mul ((_ : ℝ) / (q * (q + 2))), div_mul_cancel₀ _ R0.ne']
  ring

/-- The function lies above the tent of slope `2q` with top at `0`. -/
lemma h4_tent {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) (x : ℝ) :
    q * (q + 2) - q ^ 2 * (1 - q ^ 2) - 2 * q * |x| ≤ h4 q x := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  have e : h4 q 0 = q * (q + 2) - q ^ 2 * (1 - q ^ 2) := by
    rw [h4, pl, lo_of_ge (by linarith), mid_of_ge (by linarith) le_rfl, mid_of_le le_rfl,
      hi_of_le R0.le]; ring
  have l := (abs_le.1 (h4_lip h0 h1 hq x 0)).1
  rw [sub_zero, e] at l
  linarith

/-- The states kept by three steps: `a = R + r`, `b = -d - 2q(r - v)`, with `0 ≤ r` and `3v ≤ r`. -/
def Inv (q a b : ℝ) : Prop :=
  ∃ r v, a = q * (q + 2) + r ∧ b = -(1 - q ^ 2) - 2 * q * (r - v) ∧ 0 ≤ r ∧ 3 * v ≤ r

lemma Inv.le {q a b : ℝ} (h0 : 0 < q) (h : Inv q a b) :
    q * (q + 2) ≤ a ∧ b ≤ -(1 - q ^ 2) := by
  obtain ⟨r, v, rfl, rfl, r0, rv⟩ := h
  have : 0 ≤ 2 * q * (r - v) := mul_nonneg (by linarith) (by linarith)
  constructor <;> linarith

lemma inv_step {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) {a b c d e : ℝ}
    (h : Inv q a b) (hc : c = h4 q b - q ^ 2 * a) (hd : d = h4 q c - q ^ 2 * b)
    (he : e = h4 q d - q ^ 2 * c) : Inv q d e := by
  have hb := (h.le h0).2
  obtain ⟨r, v, rfl, rfl, r0, rv⟩ := h
  rw [h4_left h0 h1 hb] at hc
  have hc' : c = -(q ^ 2 * v) := by rw [hc]; ring
  have m := h4_tent h0 h1 hq c
  have t0 : 0 < q ^ 3 := by positivity
  have key : 0 ≤ d - q * (q + 2) ∧ 3 * (q ^ 3 * v / 2) ≤ d - q * (q + 2) := by
    rcases le_total 0 v with hv | hv
    · have ab : |c| = q ^ 2 * v := by rw [hc', abs_neg, abs_of_nonneg (by positivity)]
      rw [ab] at m
      have g : 2 * q ^ 3 * (r - 2 * v) ≤ d - q * (q + 2) := by rw [hd]; linarith
      have p1 : 0 ≤ q ^ 3 * (r - 3 * v) := mul_nonneg t0.le (by linarith)
      have p2 : 0 ≤ q ^ 3 * v := by positivity
      constructor <;> linarith
    · have hv' : 0 ≤ -v := by linarith
      have ab : |c| = -(q ^ 2 * v) := by
        rw [hc', show -(q ^ 2 * v) = q ^ 2 * -v by ring, abs_of_nonneg (by positivity)]
      rw [ab] at m
      have g : 2 * q ^ 3 * r ≤ d - q * (q + 2) := by rw [hd]; linarith
      have p1 : 0 ≤ q ^ 3 * r := by positivity
      have p2 : 0 ≤ q ^ 3 * -v := by positivity
      constructor <;> linarith
  refine ⟨d - q * (q + 2), q ^ 3 * v / 2, by ring, ?_, key.1, key.2⟩
  rw [he, h4_right h0 h1 (by linarith [key.1]), hc']; ring

/-- If some state of a run is in the invariant set, the run has no limit. -/
lemma inv_no_limit {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h4 q (x (n + 1)) - q ^ 2 * x n) {m : ℕ}
    (h : Inv q (x m) (x (m + 1))) : ¬ ∃ z, Tendsto x atTop (𝓝 z) := by
  have I : ∀ k, Inv q (x (3 * k + m)) (x (3 * k + (m + 1))) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have e1 := hx (3 * k + m)
      have e2 := hx (3 * k + m + 1)
      have e3 := hx (3 * k + m + 2)
      have := inv_step h0 h1 hq ih e1 e2 e3
      rwa [show 3 * (k + 1) + m = 3 * k + m + 1 + 2 by ring,
        show 3 * (k + 1) + (m + 1) = 3 * k + m + 2 + 2 by ring]
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  rintro ⟨z, hz⟩
  have s (c : ℕ) : Tendsto (fun k : ℕ => 3 * k + c) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have e1 := ge_of_tendsto' (hz.comp (s m)) fun k => ((I k).le h0).1
  have e2 := le_of_tendsto' (hz.comp (s (m + 1))) fun k => ((I k).le h0).2
  linarith

/-- Starts from rest at `c ≥ R` are in the invariant set at once. -/
lemma start_right {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h4 q (x (n + 1)) - q ^ 2 * x n) (hr : x 1 = x 0)
    (l : q * (q + 2) ≤ x 0) : Inv q (x 1) (x 2) := by
  have R0 : 0 < q * (q + 2) := by positivity
  have e : x 2 = h4 q (x 1) - q ^ 2 * x 0 := hx 0
  rw [hr, h4_right h0 h1 l] at e
  have : 0 ≤ q * x 0 := mul_nonneg h0.le (R0.le.trans l)
  refine ⟨x 0 - q * (q + 2), -(q * x 0 / 2), by rw [hr]; ring, by rw [e]; ring, by linarith,
    by linarith⟩

/-- Starts from rest at `c ≤ -20` are in the invariant set after four steps. -/
lemma start_left {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h4 q (x (n + 1)) - q ^ 2 * x n) (hr : x 1 = x 0)
    (l : x 0 ≤ -20) : Inv q (x 5) (x 6) := by
  have q6 : 3 / 5 < q := by nlinarith
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have b1 : 1 - q ^ 2 < 16 / 25 := by nlinarith
  have q2 : 9 / 25 < q ^ 2 := by nlinarith
  have q3 : 27 / 125 < q ^ 3 := by nlinarith
  obtain ⟨m, hm, m0⟩ : ∃ m, x 0 = -m ∧ 20 ≤ m := ⟨-x 0, by ring, by linarith⟩
  have q0m : 0 < q * m := mul_pos h0 (by linarith)
  -- `d R ≤ 1.92`, `q d < 0.64`
  have R3 : q * (q + 2) < 3 := by nlinarith
  have R0 : 0 < q * (q + 2) := by positivity
  have dR : (1 - q ^ 2) * (q * (q + 2)) ≤ 16 / 25 * 3 := mul_le_mul b1.le R3.le R0.le (by norm_num)
  have qd : 0 < q * (1 - q ^ 2) := by positivity
  have qd1 : q * (1 - q ^ 2) ≤ 1 * (16 / 25) := mul_le_mul h1.le b1.le b0.le (by norm_num)
  have qm : 9 / 25 * 20 ≤ q ^ 2 * m := mul_le_mul q2.le m0 (by norm_num) (by positivity)
  have q3m : 27 / 125 * 20 ≤ q ^ 3 * m := mul_le_mul q3.le m0 (by norm_num) (by positivity)
  have e2 : x 2 = h4 q (x 1) - q ^ 2 * x 0 := hx 0
  have e3 : x 3 = h4 q (x 2) - q ^ 2 * x 1 := hx 1
  have e4 : x 4 = h4 q (x 3) - q ^ 2 * x 2 := hx 2
  have e5 : x 5 = h4 q (x 4) - q ^ 2 * x 3 := hx 3
  have e6 : x 6 = h4 q (x 5) - q ^ 2 * x 4 := hx 4
  rw [hr, hm, h4_left h0 h1 (by linarith)] at e2
  have r2 : x 2 - q * (q + 2) = q * m / 2 + q ^ 2 * m - (1 - q ^ 2) * (q * (q + 2))
      - q * (1 - q ^ 2) / 2 := by rw [e2]; ring
  have c2 : q * (q + 2) ≤ x 2 := by linarith
  rw [hr, hm, h4_right h0 h1 c2] at e3
  have c3 : x 3 ≤ -(1 - q ^ 2) := by
    have p : 0 ≤ 2 * q * (x 2 - q * (q + 2) - q * m / 2) := mul_nonneg (by linarith) (by linarith)
    rw [e3]; linarith
  rw [h4_left h0 h1 c3] at e4
  have e4' : x 4 = -(q ^ 3 * m / 2) := by rw [e4, e3]; ring
  have c4 : x 4 ≤ -(1 - q ^ 2) := by rw [e4']; linarith
  rw [h4_left h0 h1 c4] at e5
  have val : x 5 - q * (q + 2) = 2 * q ^ 3 * ((q ^ 2 - q / 4) * m
      - (1 - q ^ 2) * (q * (q + 2)) - q * (1 - q ^ 2) / 2) - 5 / 2 * (q * (1 - q ^ 2))
      + 3 * (q ^ 4 * m / 4) := by
    rw [e5, e4', e3, e2]; ring
  have pos : 0 ≤ 2 * q ^ 3 * ((q ^ 2 - q / 4) * m
      - (1 - q ^ 2) * (q * (q + 2)) - q * (1 - q ^ 2) / 2) - 5 / 2 * (q * (1 - q ^ 2)) := by
    have a0 : 21 / 100 ≤ q ^ 2 - q / 4 := by nlinarith
    have a1 : 21 / 100 * 20 ≤ (q ^ 2 - q / 4) * m := mul_le_mul a0 m0 (by norm_num) (by linarith)
    have a2 : (1 - q ^ 2) * (q * (q + 2)) ≤ 1 := by
      nlinarith [sq_nonneg (q ^ 2 + q - 1), mul_nonneg h0.le (sub_nonneg.2 hq),
        mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq)]
    have a3 : q * (1 - q ^ 2) ≤ 77 / 200 := by nlinarith [sq_nonneg (q - 577 / 1000)]
    have a4 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ (q ^ 2 - q / 4) * m
      - (1 - q ^ 2) * (q * (q + 2)) - q * (1 - q ^ 2) / 2 by linarith)
      (by positivity : 0 ≤ 2 * q ^ 3)
    linarith
  have v0 : 0 ≤ q ^ 4 * m / 4 := by positivity
  refine ⟨x 5 - q * (q + 2), q ^ 4 * m / 4, by ring, ?_, by rw [val]; linarith,
    by rw [val]; linarith⟩
  rw [e6, h4_right h0 h1 (by linarith [val]), e4']; ring

lemma h4_fails {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h4 q (x (n + 1)) - q ^ 2 * x n) (hr : x 1 = x 0) (l : 20 ≤ |x 0|) :
    ¬ ∃ z, Tendsto x atTop (𝓝 z) := by
  rcases le_abs.1 l with l | l
  · exact inv_no_limit h0 h1 hq hx (m := 1) (start_right h0 h1 hx hr (by nlinarith))
  · exact inv_no_limit h0 h1 hq hx (m := 5) (start_left h0 h1 hq hx hr (by linarith))

/-! ### Two parabolas -/

/-- `h` for the function made of two parabolas: slope `pq` on the left, `-2q` on the right. -/
def two (q p x : ℝ) : ℝ := p * q * min x 0 - 2 * q * max x 0

lemma two_pos (q p : ℝ) {x : ℝ} (h : 0 ≤ x) : two q p x = -(2 * q) * x := by
  rw [two, min_eq_right h, max_eq_left h]; ring
lemma two_neg (q p : ℝ) {x : ℝ} (h : x ≤ 0) : two q p x = p * q * x := by
  rw [two, min_eq_left h, max_eq_right h]; ring

lemma two_lip {q p : ℝ} (h0 : 0 < q) (p0 : 0 < p) (p1 : p < 1) (x y : ℝ) :
    |two q p x - two q p y| ≤ 2 * q * |x - y| := by
  wlog hxy : y ≤ x with H
  · rw [abs_sub_comm, abs_sub_comm x y]; exact H h0 p0 p1 y x (le_of_not_ge hxy)
  have a := sub_nonneg.2 (min_le_min_right 0 hxy)
  have b := sub_nonneg.2 (max_le_max_right 0 hxy)
  have sx := min_add_max x 0
  have sy := min_add_max y 0
  have p2 := mul_nonneg h0.le a
  have p3 := mul_nonneg h0.le b
  have p4 := mul_nonneg p0.le p2
  have p5 := mul_nonneg (sub_nonneg.2 p1.le) p2
  have e : 2 * q * (x - y) = 2 * (q * (min x 0 - min y 0)) + 2 * (q * (max x 0 - max y 0)) := by
    have : x - y = (min x 0 - min y 0) + (max x 0 - max y 0) := by linarith
    rw [this]; ring
  have d : two q p x - two q p y = p * (q * (min x 0 - min y 0)) - 2 * (q * (max x 0 - max y 0)) := by
    unfold two; ring
  rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_le, e, d]
  constructor <;> linarith

/-- Four steps from a state `a ≥ 0`, `b > 0`. The number `p` satisfies `2p² + p = 2`. -/
lemma two_step {q p : ℝ} (h0 : 0 < q) (p0 : 0 < p) (hp : 2 * p ^ 2 + p = 2)
    {a b c d e f : ℝ} (a0 : 0 ≤ a) (b0 : 0 < b) (hc : c = two q p b - q ^ 2 * a)
    (hd : d = two q p c - q ^ 2 * b) (he : e = two q p d - q ^ 2 * c)
    (hf : f = two q p e - q ^ 2 * d) :
    c < 0 ∧ 0 ≤ e ∧ f = (2 * p + 1) * q ^ 4 * b := by
  have qb : 0 < q * b := mul_pos h0 b0
  have qa : 0 ≤ q ^ 2 * a := by positivity
  rw [two_pos q p b0.le] at hc
  have c0 : c < 0 := by rw [hc]; linarith
  rw [two_neg q p c0.le] at hd
  have hd' : d = -((2 * p + 1) * q ^ 2 * b + p * q ^ 3 * a) := by rw [hd, hc]; ring
  have d0 : d ≤ 0 := by rw [hd', neg_nonpos]; positivity
  rw [two_neg q p d0] at he
  have he' : e = (1 - p ^ 2) * (q ^ 4 * a) := by
    rw [he, hd', hc]; linear_combination (-(q ^ 3 * b)) * hp
  have e0 : 0 ≤ e := by
    have : 0 ≤ 1 - p ^ 2 := by linarith
    rw [he']; positivity
  rw [two_pos q p e0] at hf
  refine ⟨c0, e0, ?_⟩
  rw [hf, he', hd']; linear_combination (q ^ 5 * a) * hp

/-- A run that is in such a state at some time: its pattern of period four. -/
lemma two_run {q p : ℝ} (h0 : 0 < q) (p0 : 0 < p) (hp : 2 * p ^ 2 + p = 2)
    {x : ℕ → ℝ} (hx : ∀ n, x (n + 2) = two q p (x (n + 1)) - q ^ 2 * x n) {m : ℕ}
    (a0 : 0 ≤ x m) (b0 : 0 < x (m + 1)) (k : ℕ) :
    0 ≤ x (4 * k + m) ∧ x (4 * k + (m + 1)) = ((2 * p + 1) * q ^ 4) ^ k * x (m + 1) ∧
      x (4 * k + (m + 2)) < 0 := by
  have S := fun (n : ℕ) (u : 0 ≤ x n) (v : 0 < x (n + 1)) =>
    two_step h0 p0 hp u v (hx n) (hx (n + 1)) (hx (n + 2)) (hx (n + 3))
  have l0 : 0 < (2 * p + 1) * q ^ 4 := by positivity
  have I : 0 ≤ x (4 * k + m) ∧ x (4 * k + m + 1) = ((2 * p + 1) * q ^ 4) ^ k * x (m + 1) := by
    induction k with
    | zero => simpa using a0
    | succ k ih =>
      have v : 0 < x (4 * k + m + 1) := by rw [ih.2]; positivity
      obtain ⟨-, u, w⟩ := S _ ih.1 v
      rw [show 4 * (k + 1) + m = 4 * k + m + 2 + 2 by ring]
      refine ⟨u, ?_⟩
      rw [show 4 * k + m + 2 + 2 + 1 = 4 * k + m + 3 + 2 by ring, w, ih.2, pow_succ]; ring
  have v : 0 < x (4 * k + m + 1) := by rw [I.2]; positivity
  exact ⟨I.1, I.2, (S _ I.1 v).1⟩

/-- Every start from rest except `0` reaches such a state after at most two steps. -/
lemma two_start {q p : ℝ} (h0 : 0 < q) (h1 : q < 1) (p34 : 3 / 4 < p) (hpq : p ≤ q)
    {x : ℕ → ℝ} (hx : ∀ n, x (n + 2) = two q p (x (n + 1)) - q ^ 2 * x n) (hr : x 1 = x 0)
    (hne : x 0 ≠ 0) : ∃ m, 0 ≤ x m ∧ 0 < x (m + 1) := by
  rcases lt_or_gt_of_ne hne with hs | hs
  · have c0 : 0 < -x 0 := by linarith
    have e2 : x 2 = two q p (x 1) - q ^ 2 * x 0 := hx 0
    have e3 : x 3 = two q p (x 2) - q ^ 2 * x 1 := hx 1
    rw [hr, two_neg q p hs.le] at e2
    have e2' : x 2 = q * (q - p) * -x 0 := by rw [e2]; ring
    have x2 : 0 ≤ x 2 := by
      have := sub_nonneg.2 hpq
      rw [e2']; positivity
    rw [two_pos q p x2, hr, e2'] at e3
    have e3' : x 3 = q ^ 2 * (1 - 2 * (q - p)) * -x 0 := by rw [e3]; ring
    refine ⟨2, x2, ?_⟩
    have : 0 < 1 - 2 * (q - p) := by linarith
    rw [show 2 + 1 = 3 from rfl, e3']; positivity
  · exact ⟨0, hs.le, by rw [zero_add, hr]; exact hs⟩

lemma two_fails {q p : ℝ} (h0 : 0 < q) (h1 : q < 1) (p34 : 3 / 4 < p)
    (hp : 2 * p ^ 2 + p = 2) (hpq : p ≤ q) (h3 : 1 ≤ (2 * p + 1) * q ^ 4) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = two q p (x (n + 1)) - q ^ 2 * x n) (hr : x 1 = x 0) (hne : x 0 ≠ 0) :
    (¬ ∃ z, Tendsto x atTop (𝓝 z)) ∧ (1 < (2 * p + 1) * q ^ 4 → ∀ C, ∃ n, C < x n) := by
  obtain ⟨m, a0, b0⟩ := two_start h0 h1 p34 hpq hx hr hne
  have T := two_run h0 (by linarith) hp hx a0 b0
  constructor
  · rintro ⟨z, hz⟩
    have s (c : ℕ) : Tendsto (fun k : ℕ => 4 * k + c) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have e1 := ge_of_tendsto' (hz.comp (s (m + 1))) (b := x (m + 1)) fun k => by
      simp only [Function.comp]
      rw [(T k).2.1]
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ h3 (n := k)) b0.le
      linarith
    have e2 := le_of_tendsto' (hz.comp (s (m + 2))) (b := 0) fun k => (T k).2.2.le
    linarith
  · intro hs C
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / x (m + 1)) hs
    rw [div_lt_iff₀ b0] at hk
    exact ⟨_, hk.trans_eq (T k).2.1.symm⟩

/-! ### Boundedness up to the threshold -/

/-- One-sided tangent bound for a primitive of a 1-Lipschitz function. -/
lemma tangent_bound {w W : ℝ → ℝ} (hw : ∀ x y, |w x - w y| ≤ |x - y|)
    (hW : ∀ x, HasDerivAt W (w x) x) (u v : ℝ) :
    W u + w u * (v - u) - (v - u) ^ 2 / 2 ≤ W v := by
  let φ : ℝ → ℝ := fun x => W x - w u * x + (x - u) ^ 2 / 2
  have hφ : ∀ x, HasDerivAt φ (w x - w u + (x - u)) x := by
    intro x
    have h1 := (hW x).sub ((hasDerivAt_id x).const_mul (w u))
    have h2 := (((hasDerivAt_id x).sub_const u).pow 2).div_const 2
    have := h1.add h2
    refine this.congr_deriv ?_
    simp
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  suffices φ u ≤ φ v by simp only [φ] at this; nlinarith
  rcases lt_trichotomy u v with h | h | h
  · obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope φ _ h hc.continuousOn (fun x _ => hφ x)
    have h1 := (abs_le.1 (hw c u)).1
    rw [abs_of_pos (sub_pos.2 hcm.1)] at h1
    have : 0 ≤ (φ v - φ u) / (v - u) := by rw [← hce]; linarith
    have h3 : 0 < v - u := sub_pos.2 h
    have := (le_div_iff₀ h3).1 this
    linarith
  · rw [h]
  · obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope φ _ h hc.continuousOn (fun x _ => hφ x)
    have h1 := (abs_le.1 (hw c u)).2
    rw [abs_of_neg (sub_neg.2 hcm.2)] at h1
    have : (φ u - φ v) / (u - v) ≤ 0 := by rw [← hce]; linarith
    have h3 : 0 < u - v := sub_pos.2 h
    have := (div_le_iff₀ h3).1 this
    linarith

/-- Interpolation inequality for a primitive of a 1-Lipschitz function. -/
lemma interp {w W : ℝ → ℝ} (hw : ∀ x y, |w x - w y| ≤ |x - y|)
    (hW : ∀ x, HasDerivAt W (w x) x) (u v : ℝ) :
    w u * (v - u) + (v - u) * (w v - w u) / 2 - ((v - u) ^ 2 - (w v - w u) ^ 2) / 4
      ≤ W v - W u := by
  have h1 := tangent_bound hw hW u (u + ((v - u) - (w v - w u)) / 2)
  have h2 := tangent_bound (w := fun z => -w z) (W := fun z => -W z)
    (fun x y => by rw [show -w x - -w y = -(w x - w y) by ring, abs_neg]; exact hw x y)
    (fun x => (hW x).neg) v (u + ((v - u) - (w v - w u)) / 2)
  nlinarith

/-- `S`, the quadratic part of the Lyapunov function. -/
def Sq (q a b c : ℝ) : ℝ :=
  (q ^ 2 / 2 - q ^ 4) * a ^ 2 + (q ^ 4 - q ^ 3 - q ^ 2 + q) * (a * b)
  - (q ^ 3 + q ^ 2 + q) * (a * c) + (-q ^ 4 / 2 + q ^ 3 + 2 * q ^ 2 + q + 1 / 2) * b ^ 2
  + (q ^ 3 + q ^ 2 - q - 1) * (b * c) - q ^ 2 / 2 * c ^ 2

/-- The quadratic part dominates `4 q² (y² - w²)` on the graph `2 q w = c + q² a`. -/
lemma Sq_ge {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (a b c : ℝ) :
    (2 * q * b) ^ 2 - (c + q ^ 2 * a) ^ 2 ≤ Sq q a b c := by
  set A := q ^ 4 - q ^ 3 - q ^ 2 + q + 4 with hA
  set C := q ^ 3 - q ^ 2 + 3 * q + 1 with hC
  have hq2 : 0 < q ^ 2 := by positivity
  have hq3 : q ^ 3 < q ^ 2 := by nlinarith
  have hq21 : q ^ 2 < 1 := by nlinarith
  have A0 : 0 < A := by have := pow_pos h0 4; rw [hA]; nlinarith
  have rest : 0 ≤ q * A * b ^ 2 - 2 * q * (1 + q) * (q ^ 2 - 2 * q + 3) * (b * c) + C * c ^ 2 := by
    have hqA : 0 < q * A := mul_pos h0 A0
    have det : q * A * C - (q * (1 + q) * (q ^ 2 - 2 * q + 3)) ^ 2
        = 4 * q * (1 - q) * (q ^ 3 + 2 * q + 1) := by rw [hA, hC]; ring
    have key : 0 ≤ q * A * (q * A * b ^ 2 - 2 * q * (1 + q) * (q ^ 2 - 2 * q + 3) * (b * c)
        + C * c ^ 2) := by
      have e : q * A * (q * A * b ^ 2 - 2 * q * (1 + q) * (q ^ 2 - 2 * q + 3) * (b * c)
        + C * c ^ 2) = (q * A * b - q * (1 + q) * (q ^ 2 - 2 * q + 3) * c) ^ 2
          + (q * A * C - (q * (1 + q) * (q ^ 2 - 2 * q + 3)) ^ 2) * c ^ 2 := by ring
      rw [e, det]
      have : 0 ≤ 4 * q * (1 - q) * (q ^ 3 + 2 * q + 1) := by
        have := sub_pos.2 h1; positivity
      positivity
    exact nonneg_of_mul_nonneg_right key hqA
  have e : 2 * (Sq q a b c - ((2 * q * b) ^ 2 - (c + q ^ 2 * a) ^ 2))
      = (q * a + (1 - q) ^ 2 * (1 + q) * b - (q ^ 2 - q + 1) * c) ^ 2
        + (1 - q) * (q * A * b ^ 2 - 2 * q * (1 + q) * (q ^ 2 - 2 * q + 3) * (b * c)
          + C * c ^ 2) := by
    rw [hA, hC]; unfold Sq; ring
  have := mul_nonneg (sub_nonneg.2 h1.le) rest
  nlinarith [sq_nonneg (q * a + (1 - q) ^ 2 * (1 + q) * b - (q ^ 2 - q + 1) * c)]

/-- The same form also controls the last coordinate. -/
lemma Sq_coer {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (a b c : ℝ) :
    4 * q * (1 - q) ^ 2 * (q ^ 3 + 2 * q + 1) * c ^ 2 ≤
      2 * (q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4))
        * (Sq q a b c - ((2 * q * b) ^ 2 - (c + q ^ 2 * a) ^ 2)) := by
  have A0 : 0 < q ^ 4 - q ^ 3 - q ^ 2 + q + 4 := by
    have := pow_pos h0 4
    have : q ^ 3 < q ^ 2 := by nlinarith [pow_pos h0 2]
    nlinarith
  have p0 := sub_pos.2 h1
  have e : 2 * (q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4))
        * (Sq q a b c - ((2 * q * b) ^ 2 - (c + q ^ 2 * a) ^ 2))
      = 4 * q * (1 - q) ^ 2 * (q ^ 3 + 2 * q + 1) * c ^ 2
        + q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4)
          * (q * a + (1 - q) ^ 2 * (1 + q) * b - (q ^ 2 - q + 1) * c) ^ 2
        + (1 - q) * (q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4) * b
          - q * (1 + q) * (q ^ 2 - 2 * q + 3) * c) ^ 2 := by
    unfold Sq; ring
  rw [e]
  have k1 : 0 ≤ q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4)
          * (q * a + (1 - q) ^ 2 * (1 + q) * b - (q ^ 2 - q + 1) * c) ^ 2 := by positivity
  have k2 : 0 ≤ (1 - q) * (q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4) * b
          - q * (1 + q) * (q ^ 2 - 2 * q + 3) * c) ^ 2 := by positivity
  linarith

/-- Up to the threshold all runs are bounded, normalised form. -/
lemma bdd0 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : q + q ^ 2 ≤ 1) {w : ℝ → ℝ}
    (hw : ∀ x y, |w x - w y| ≤ |x - y|) (w0 : w 0 = 0) {y : ℕ → ℝ}
    (hy : ∀ n, y (n + 2) + q ^ 2 * y n = 2 * q * w (y (n + 1))) :
    ∃ B, ∀ n, y (n + 2) ^ 2 ≤ B := by
  have wc : Continuous w := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    simpa [Real.dist_eq] using hw x y
  let W : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, w t
  have hW : ∀ x, HasDerivAt W (w x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (wc.intervalIntegrable _ _)
      (wc.stronglyMeasurableAtFilter _ _) wc.continuousAt
  have W0 : W 0 = 0 := by simp [W]
  let F : ℝ → ℝ := fun x => (x ^ 2 - w x ^ 2) / 2 + 2 * W x - x * w x
  let V : ℕ → ℝ := fun n => Sq q (y n) (y (n + 1)) (y (n + 2)) - 4 * q ^ 2 * F (y (n + 1))
  set η := 1 - q - q ^ 2 with hη
  have η0 : 0 ≤ η := by linarith
  set A := q * (q ^ 4 - q ^ 3 - q ^ 2 + q + 4) with hA
  set D := 4 * q * (1 - q) ^ 2 * (q ^ 3 + 2 * q + 1) with hD
  have A0 : 0 < A := by
    have := pow_pos h0 4
    have : q ^ 3 < q ^ 2 := by nlinarith [pow_pos h0 2]
    exact mul_pos h0 (by nlinarith)
  have D0 : 0 < D := by have := sub_pos.2 h1; positivity
  have V0 : ∀ n, D * y (n + 2) ^ 2 ≤ 2 * A * V n := by
    intro n
    have a1 := Sq_coer h0 h1 (y n) (y (n + 1)) (y (n + 2))
    have a2 := interp hw hW (y (n + 1)) 0
    rw [W0, w0] at a2
    have a3 : F (y (n + 1)) ≤ y (n + 1) ^ 2 - w (y (n + 1)) ^ 2 := by simp only [F]; nlinarith
    rw [hy n] at a1
    have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 4 * q ^ 2)
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    simp only [V]; nlinarith
  have Vd : ∀ n, V (n + 1) + 2 * q * η * (y (n + 2) - y (n + 1)) ^ 2 ≤ V n := by
    intro n
    have a := interp hw hW (y (n + 1)) (y (n + 2))
    have e1 := hy n
    have e2 := hy (n + 1)
    have e2' : y (n + 1 + 2) + q ^ 2 * y (n + 1) = 2 * q * w (y (n + 2)) := e2
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 8 * q ^ 2)
    have id : V n - V (n + 1) - 2 * q * η * (y (n + 2) - y (n + 1)) ^ 2
        - (q * y (n + 2) + (1 - q ^ 2) * y (n + 1) + q * y n - q * y (n + 1 + 2)
          - (1 - q ^ 2) * y (n + 2) - q * y (n + 1)) ^ 2 / 2
        = 8 * q ^ 2 * (W (y (n + 2)) - W (y (n + 1)))
        - 8 * q ^ 2 * (w (y (n + 1)) * (y (n + 2) - y (n + 1))
          + (y (n + 2) - y (n + 1)) * (w (y (n + 2)) - w (y (n + 1))) / 2
          - ((y (n + 2) - y (n + 1)) ^ 2 - (w (y (n + 2)) - w (y (n + 1))) ^ 2) / 4) := by
      have c1 : y (n + 2) = 2 * q * w (y (n + 1)) - q ^ 2 * y n := by linarith
      have c2 : y (n + 1 + 2) = 2 * q * w (y (n + 2)) - q ^ 2 * y (n + 1) := by linarith
      simp only [V, F, Sq, hη]
      rw [show y (n + 1 + 1) = y (n + 2) from rfl, c2]
      generalize w (y (n + 2)) = w2 at *
      generalize W (y (n + 2)) = W2 at *
      rw [c1]
      ring
    nlinarith [sq_nonneg (q * y (n + 2) + (1 - q ^ 2) * y (n + 1) + q * y n - q * y (n + 1 + 2)
          - (1 - q ^ 2) * y (n + 2) - q * y (n + 1))]
  have Vanti : Antitone V := antitone_nat_of_succ_le fun n => by
    have := Vd n
    have p : 0 ≤ 2 * q * η * (y (n + 2) - y (n + 1)) ^ 2 := by positivity
    linarith
  refine ⟨2 * A * V 0 / D, fun n => ?_⟩
  rw [le_div_iff₀ D0, mul_comm]
  exact (V0 n).trans (mul_le_mul_of_nonneg_left (Vanti (Nat.zero_le n)) (by linarith))

/-- A `2q`-Lipschitz `h` has a point with `h z = (1 + q²) z`: the minimiser. -/
lemma fixed_point {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {h : ℝ → ℝ}
    (hh : ∀ x y, |h x - h y| ≤ 2 * q * |x - y|) : ∃ z, (1 + q ^ 2) * z - h z = 0 := by
  have q2 : 0 < 2 * q := by linarith
  have hc : Continuous h := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * q).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ q2.le]; exact hh x y
  have c0 : 0 < (1 - q) ^ 2 := by have := sub_pos.2 h1; positivity
  set M := |h 0| / (1 - q) ^ 2 with hM
  have M0 : 0 ≤ M := by positivity
  have hMe : (1 - q) ^ 2 * M = |h 0| := by rw [hM]; field_simp
  have b1 := abs_le.1 (hh M 0)
  have b2 := abs_le.1 (hh (-M) 0)
  rw [sub_zero, abs_neg, abs_of_nonneg M0] at b2
  rw [sub_zero, abs_of_nonneg M0] at b1
  have s1 := le_abs_self (h 0)
  have s2 := neg_abs_le (h 0)
  refine mem_range_of_exists_le_of_exists_ge (f := fun z => (1 + q ^ 2) * z - h z)
    (by fun_prop) ⟨-M, ?_⟩ ⟨M, ?_⟩
  · nlinarith [b2.1]
  · nlinarith [b1.2]

/-- Up to the threshold all runs are bounded, for a general `2q`-Lipschitz map. -/
lemma bdd_core {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : q + q ^ 2 ≤ 1) {h : ℝ → ℝ}
    (hh : ∀ x y, |h x - h y| ≤ 2 * q * |x - y|) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h (x (n + 1)) - q ^ 2 * x n) : ∃ C, ∀ n, |x n| ≤ C := by
  have q2 : 0 < 2 * q := by linarith
  obtain ⟨z, hz⟩ := fixed_point h0 h1 hh
  obtain ⟨B, hB⟩ := bdd0 h0 h1 hq (w := fun y => (h (y + z) - h z) / (2 * q)) (y := fun n => x n - z)
    (fun a b => by
      rw [show (h (a + z) - h z) / (2 * q) - (h (b + z) - h z) / (2 * q)
        = (h (a + z) - h (b + z)) / (2 * q) by ring, abs_div, abs_of_pos q2, div_le_iff₀ q2]
      have := hh (a + z) (b + z)
      rw [show a + z - (b + z) = a - b by ring] at this
      linarith)
    (by simp)
    (fun n => by
      have e : x (n + 1) - z + z = x (n + 1) := by ring
      simp only [e]
      rw [mul_div_cancel₀ _ q2.ne', hx n]
      linarith)
  refine ⟨|x 0| + |x 1| + (|B| + 1 + |z|), fun n => ?_⟩
  have a0 := abs_nonneg (x 0)
  have a1 := abs_nonneg (x 1)
  have a2 := abs_nonneg B
  have a3 := abs_nonneg z
  match n with
  | 0 => linarith
  | 1 => linarith
  | n + 2 =>
    have b1 := hB n
    have b2 := le_abs_self B
    have b3 : |x (n + 2) - z| ≤ |B| + 1 := by
      refine abs_le_of_sq_le_sq ?_ (by linarith)
      nlinarith
    have b4 := abs_add_le (x (n + 2) - z) z
    rw [sub_add_cancel] at b4
    linarith

/-! ### The heavy-ball method with Polyak's parameters -/

/-- `f : ℝ → ℝ` is differentiable, `μ`-strongly convex, and `f'` is `L`-Lipschitz. -/
structure InClass (μ L : ℝ) (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  strong : ConvexOn ℝ univ (fun x => f x - μ / 2 * x ^ 2)
  smooth : ∀ x y, |deriv f x - deriv f y| ≤ L * |x - y|

/-- The class is not empty: it contains the quadratic `μ x² / 2`. -/
lemma quad_inClass {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    InClass μ L (fun x => μ / 2 * x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => μ / 2 * x ^ 2) (μ * x) x := fun x =>
    ((hasDerivAt_pow 2 x).const_mul (μ / 2)).congr_deriv (by
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  have dd : deriv (fun x : ℝ => μ / 2 * x ^ 2) = fun x => μ * x := funext fun x => (hd x).deriv
  refine ⟨fun x => (hd x).differentiableAt, ?_, fun x y => ?_⟩
  · simpa using convexOn_const (0:ℝ) convex_univ
  · rw [dd]
    simp only
    rw [← mul_sub, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)

/-- Polyak's step size `4 / (√L + √μ)²`. -/
def step (μ L : ℝ) : ℝ := 4 / (√L + √μ) ^ 2
/-- Polyak's momentum `((√L - √μ) / (√L + √μ))²`. -/
def mom (μ L : ℝ) : ℝ := ((√L - √μ) / (√L + √μ)) ^ 2

/-- `x` is a heavy-ball run with Polyak's parameters (`x 0` plays the role of `x₋₁`). -/
def IsRun (μ L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 2) = x (n + 1) - step μ L * deriv f (x (n + 1)) + mom μ L * (x (n + 1) - x n)

/-- The number `q = (√L - √μ)/(√L + √μ)`. -/
def qq (μ L : ℝ) : ℝ := (√L - √μ) / (√L + √μ)

lemma params {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    0 < qq μ L ∧ qq μ L < 1 ∧ 0 < step μ L ∧ mom μ L = qq μ L ^ 2 ∧
    step μ L * L = (1 + qq μ L) ^ 2 ∧ step μ L * μ = (1 - qq μ L) ^ 2 := by
  have b0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have ab : √μ < √L := Real.sqrt_lt_sqrt hμ.le hL
  have a0 : 0 < √L := b0.trans ab
  have s0 : 0 < √L + √μ := by linarith
  have e1 : L = √L ^ 2 := (Real.sq_sqrt (hμ.trans hL).le).symm
  have e2 : μ = √μ ^ 2 := (Real.sq_sqrt hμ.le).symm
  refine ⟨div_pos (by linarith) s0, (div_lt_one s0).2 (by linarith), by unfold step; positivity,
    rfl, ?_, ?_⟩
  · unfold step qq
    rw [show 4 / (√L + √μ) ^ 2 * L = 4 / (√L + √μ) ^ 2 * √L ^ 2 by rw [← e1]]
    field_simp; ring
  · unfold step qq
    rw [show 4 / (√L + √μ) ^ 2 * μ = 4 / (√L + √μ) ^ 2 * √μ ^ 2 by rw [← e2]]
    field_simp; ring

lemma threshold {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    L / μ < 9 + 4 * √5 ↔ qq μ L + qq μ L ^ 2 < 1 := by
  have b0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have ab : √μ < √L := Real.sqrt_lt_sqrt hμ.le hL
  have a0 : 0 < √L := b0.trans ab
  have s0 : 0 < √L + √μ := by linarith
  have e1 : √L ^ 2 = L := Real.sq_sqrt (hμ.trans hL).le
  have e2 : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have r0 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have r2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have L1 : L / μ < 9 + 4 * √5 ↔ √L < (2 + √5) * √μ := by
    rw [div_lt_iff₀ hμ]
    have e : (9 + 4 * √5) * μ = ((2 + √5) * √μ) ^ 2 := by rw [mul_pow, e2]; nlinarith
    have hp : 0 ≤ (2 + √5) * √μ := by positivity
    have k : √L ^ 2 < ((2 + √5) * √μ) ^ 2 ↔ √L < (2 + √5) * √μ :=
      pow_lt_pow_iff_left₀ a0.le hp two_ne_zero
    rw [e1, ← e] at k
    exact k
  have L2 : qq μ L + qq μ L ^ 2 < 1 ↔ √L ^ 2 - 4 * √L * √μ - √μ ^ 2 < 0 := by
    have : qq μ L + qq μ L ^ 2 - 1
        = (√L ^ 2 - 4 * √L * √μ - √μ ^ 2) / (√L + √μ) ^ 2 := by
      unfold qq; field_simp; ring
    rw [← sub_neg, this, div_neg_iff]
    have : 0 < (√L + √μ) ^ 2 := by positivity
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · linarith
      · exact h
    · intro h; exact Or.inr ⟨h, this⟩
  rw [L1, L2]
  have fac : √L ^ 2 - 4 * √L * √μ - √μ ^ 2
      = (√L - (2 + √5) * √μ) * (√L + (√5 - 2) * √μ) := by
    linear_combination (√μ ^ 2) * r2
  have g : 0 < √L + (√5 - 2) * √μ := by
    have : (2:ℝ) < √5 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have := mul_pos (sub_pos.2 this) b0
    linarith
  rw [fac]
  constructor
  · intro h; exact mul_neg_of_neg_of_pos (by linarith) g
  · intro h; by_contra hc
    have := mul_nonneg (by linarith : 0 ≤ √L - (2 + √5) * √μ) g.le
    linarith

/-- The non-strict form of `threshold`. -/
lemma threshold_le {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (hκ : L / μ ≤ 9 + 4 * √5) :
    qq μ L + qq μ L ^ 2 ≤ 1 := by
  have b0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have ab : √μ < √L := Real.sqrt_lt_sqrt hμ.le hL
  have s0 : 0 < √L + √μ := by linarith
  have e2 : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have r2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have L1 : √L ≤ (2 + √5) * √μ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, e2]
    have := (div_le_iff₀ hμ).1 hκ
    nlinarith
  have r3 : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have g : 0 ≤ √L + (√5 - 2) * √μ := by
    have := mul_nonneg (sub_nonneg.2 r3) b0.le
    linarith
  have fac : √L ^ 2 - 4 * √L * √μ - √μ ^ 2
      = (√L - (2 + √5) * √μ) * (√L + (√5 - 2) * √μ) := by
    linear_combination (√μ ^ 2) * r2
  have e : qq μ L + qq μ L ^ 2 - 1
      = (√L ^ 2 - 4 * √L * √μ - √μ ^ 2) / (√L + √μ) ^ 2 := by
    unfold qq; field_simp; ring
  have : (√L ^ 2 - 4 * √L * √μ - √μ ^ 2) / (√L + √μ) ^ 2 ≤ 0 := by
    rw [fac]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) g) (by positivity)
  linarith

/-- Every `2q`-Lipschitz `h` comes from a function of the class. -/
lemma realize {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) {h : ℝ → ℝ}
    (lip : ∀ x y, |h x - h y| ≤ 2 * qq μ L * |x - y|) :
    ∃ f, InClass μ L f ∧
      (∀ x : ℕ → ℝ, IsRun μ L f x → ∀ n, x (n + 2) = h (x (n + 1)) - qq μ L ^ 2 * x n) ∧
      (∀ z, deriv f z = 0 ↔ h z = (1 + qq μ L ^ 2) * z) := by
  obtain ⟨q0, q1, st, hm, sL, sμ⟩ := params hμ hL
  set q := qq μ L with hqdef
  set γ := step μ L with hγ
  have q2 : 0 < 2 * q := by linarith
  have hc : Continuous (h) := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * q).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ q2.le]; exact lip x y
  let g : ℝ → ℝ := fun x => ((1 + q ^ 2) * x - h x) / γ
  have gc : Continuous g := by fun_prop
  let f : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, g t
  have hf : ∀ x, HasDerivAt f (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt
  have df : deriv f = g := funext fun x => (hf x).deriv
  have gmono : ∀ x y, x ≤ y → μ * (y - x) ≤ g y - g x ∧ g y - g x ≤ L * (y - x) := by
    intro x y hxy
    have b := abs_le.1 (lip y x)
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at b
    have e : g y - g x = ((1 + q ^ 2) * (y - x) - (h y - h x)) / γ := by
      simp only [g]; ring
    rw [e, le_div_iff₀ st, div_le_iff₀ st]
    constructor
    · rw [show μ * (y - x) * γ = γ * μ * (y - x) by ring, sμ]; nlinarith [b.2]
    · rw [show L * (y - x) * γ = γ * L * (y - x) by ring, sL]; nlinarith [b.1]
  have cls : InClass μ L f := by
    refine ⟨fun x => (hf x).differentiableAt, ?_, ?_⟩
    · have hd : ∀ x, HasDerivAt (fun x => f x - μ / 2 * x ^ 2) (g x - μ * x) x := by
        intro x
        refine ((hf x).sub ((hasDerivAt_pow 2 x).const_mul (μ / 2))).congr_deriv ?_
        simp; ring
      refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
      rw [show deriv (fun x => f x - μ / 2 * x ^ 2) = fun x => g x - μ * x from
        funext fun x => (hd x).deriv]
      intro x y hxy
      have := (gmono x y hxy).1
      simp only; linarith
    · intro x y
      rw [df]
      have half : ∀ x y, y ≤ x → |g x - g y| ≤ L * (x - y) := by
        intro x y hxy
        have := gmono y x hxy
        have p : 0 ≤ μ * (x - y) := mul_nonneg hμ.le (sub_nonneg.2 hxy)
        rw [abs_of_nonneg (by linarith)]
        exact this.2
      rcases le_total y x with hxy | hxy
      · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact half x y hxy
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact half y x hxy
  refine ⟨f, cls, fun x hx n => ?_, fun z => ?_⟩
  · rw [hx n, df, hm, ← hγ]
    have : γ * g (x (n + 1)) = (1 + q ^ 2) * x (n + 1) - h (x (n + 1)) := by
      simp only [g]; field_simp
    rw [this]; ring
  · rw [df]
    simp only [g]
    rw [div_eq_zero_iff, or_iff_left st.ne', sub_eq_zero, eq_comm]

/-- Every function has a run from rest at every point. -/
lemma exists_run (μ L : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    ∃ x : ℕ → ℝ, IsRun μ L f x ∧ x 1 = x 0 ∧ x 0 = c := by
  let s : ℕ → ℝ × ℝ := fun n => Nat.rec (c, c)
    (fun _ p => (p.2, p.2 - step μ L * deriv f p.2 + mom μ L * (p.2 - p.1))) n
  exact ⟨fun n => (s n).1, fun n => rfl, rfl, rfl⟩

/-- **All starts at distance at least `δ` fail, for every condition number from the threshold on.** -/
theorem far_starts_fail {μ L : ℝ} (hμ : 0 < μ) (hκ : 9 + 4 * √5 ≤ L / μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f, InClass μ L f ∧ (∀ z, deriv f z = 0 ↔ z = 0) ∧
      ∀ x : ℕ → ℝ, IsRun μ L f x → x 1 = x 0 → δ ≤ |x 0| → ¬ ∃ z, Tendsto x atTop (𝓝 z) := by
  have hL : μ < L := by
    have : (1:ℝ) < L / μ := by have := Real.sqrt_nonneg 5; linarith
    rwa [one_lt_div hμ] at this
  obtain ⟨q0, q1, -⟩ := params hμ hL
  have hq : 1 ≤ qq μ L + qq μ L ^ 2 := by
    by_contra hc
    exact absurd ((threshold hμ hL).2 (not_le.1 hc)) (not_lt.2 hκ)
  set q := qq μ L with hqdef
  have lip := h4_lip q0 q1 hq
  obtain ⟨z0, hz0⟩ := fixed_point q0 q1 lip
  -- move the minimiser to `0` and scale by `s`
  obtain ⟨s, hs⟩ : ∃ s, s = (20 + |z0|) / δ := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; have := abs_nonneg z0; positivity
  let g : ℝ → ℝ := fun x => (h4 q (z0 + s * x) - h4 q z0) / s
  have glip : ∀ x y, |g x - g y| ≤ 2 * q * |x - y| := by
    intro x y
    have := lip (z0 + s * x) (z0 + s * y)
    rw [show z0 + s * x - (z0 + s * y) = s * (x - y) by ring, abs_mul, abs_of_pos s0] at this
    rw [show g x - g y = (h4 q (z0 + s * x) - h4 q (z0 + s * y)) / s by simp only [g]; ring,
      abs_div, abs_of_pos s0, div_le_iff₀ s0]
    linarith
  obtain ⟨f, cls, run, crit⟩ := realize hμ hL glip
  have g0 : g 0 = 0 := by simp [g]
  refine ⟨f, cls, fun z => ?_, fun x hx hr l => ?_⟩
  · rw [crit]
    constructor
    · intro h
      have b := glip z 0
      rw [g0, sub_zero, sub_zero, h, abs_mul, abs_of_pos (by positivity)] at b
      have : (1 - q) ^ 2 * |z| ≤ 0 := by linarith
      have p : 0 < (1 - q) ^ 2 := by have := sub_pos.2 q1; positivity
      have := abs_nonneg z
      exact abs_eq_zero.1 (le_antisymm (by nlinarith) this)
    · rintro rfl; rw [g0, mul_zero]
  · have R := run x hx
    have H := h4_fails q0 q1 hq (x := fun n => z0 + s * x n) (fun n => by
      have e := R n
      simp only [g] at e
      rw [← hqdef] at e
      have k : s * ((h4 q (z0 + s * x (n + 1)) - h4 q z0) / s) = h4 q (z0 + s * x (n + 1)) - h4 q z0 := by
        field_simp
      have : s * x (n + 2) = h4 q (z0 + s * x (n + 1)) - h4 q z0 - q ^ 2 * (s * x n) := by
        rw [e]; linear_combination k
      rw [this]; linarith) (by simp only [hr]) (by
      have a1 := abs_sub_abs_le_abs_sub (s * x 0) (-z0)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos s0, add_comm (s * x 0)] at a1
      have a2 := mul_le_mul_of_nonneg_left l s0.le
      have a3 : s * δ = 20 + |z0| := by rw [hs]; field_simp
      change 20 ≤ |z0 + s * x 0|
      linarith)
    rintro ⟨z, hz⟩
    exact H ⟨z0 + s * z, (hz.const_mul s).const_add z0⟩

/-- **Two parabolas.** With `u⁴ = (1+√17)/2` and `L/μ ≥ ((u+1)/(u-1))²`, one function fails from every rest
start except its minimiser; strictly above this number all these runs are unbounded. -/
theorem every_start {μ L u : ℝ} (hμ : 0 < μ) (hu : 1 < u) (h4 : u ^ 4 = (1 + √17) / 2)
    (hκ : ((u + 1) / (u - 1)) ^ 2 ≤ L / μ) :
    ∃ f, InClass μ L f ∧ (∀ z, deriv f z = 0 ↔ z = 0) ∧
      ∀ x : ℕ → ℝ, IsRun μ L f x → x 1 = x 0 → x 0 ≠ 0 →
        (¬ ∃ z, Tendsto x atTop (𝓝 z)) ∧
        (((u + 1) / (u - 1)) ^ 2 < L / μ → ∀ C, ∃ n, C < x n) := by
  have r2 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have r1 : 4 < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r3 : √17 < 21 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have u1 : 0 < u - 1 := by linarith
  have t1 : 1 < (u + 1) / (u - 1) := by rw [lt_div_iff₀ u1]; linarith
  have hL : μ < L := by
    have : 1 < ((u + 1) / (u - 1)) ^ 2 := one_lt_pow₀ t1 (by norm_num)
    rw [← one_lt_div hμ]; linarith
  obtain ⟨q0, q1, -⟩ := params hμ hL
  have b0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have s0 : 0 < √L + √μ := by have := Real.sqrt_nonneg L; linarith
  have e' : u * qq μ L = u * (√L - √μ) / (√L + √μ) := by unfold qq; rw [mul_div_assoc]
  have uq : 1 ≤ u * qq μ L := by
    have ab : (u + 1) / (u - 1) * √μ ≤ √L := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hμ.le]; exact (le_div_iff₀ hμ).1 hκ
    rw [div_mul_eq_mul_div, div_le_iff₀ u1] at ab
    rw [e', le_div_iff₀ s0]; linarith
  have uq' : ((u + 1) / (u - 1)) ^ 2 < L / μ → 1 < u * qq μ L := by
    intro hs
    have ab : (u + 1) / (u - 1) * √μ < √L := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [mul_pow, Real.sq_sqrt hμ.le]; exact (lt_div_iff₀ hμ).1 hs
    rw [div_mul_eq_mul_div, div_lt_iff₀ u1] at ab
    rw [e', lt_div_iff₀ s0]; linarith
  set q := qq μ L with hqdef
  obtain ⟨p, hpd⟩ : ∃ p, p = (√17 - 1) / 4 := ⟨_, rfl⟩
  have p34 : 3 / 4 < p := by rw [hpd]; linarith
  have p45 : p < 4 / 5 := by rw [hpd]; linarith
  have hp : 2 * p ^ 2 + p = 2 := by rw [hpd]; linear_combination r2 / 8
  have lam : (2 * p + 1) * q ^ 4 = (u * q) ^ 4 := by rw [mul_pow, h4, hpd]; ring
  have h3 : 1 ≤ (2 * p + 1) * q ^ 4 := by rw [lam]; exact one_le_pow₀ uq
  have hpq : p ≤ q := by
    by_contra hc
    have a := pow_lt_pow_left₀ (not_le.1 hc) q0.le (four_ne_zero)
    have b : (2 * p + 1) * p ^ 4 = 5 / 2 * p - 1 := by
      linear_combination (p ^ 3 + p - 1 / 2) * hp
    have c := mul_lt_mul_of_pos_left a (by linarith : 0 < 2 * p + 1)
    linarith
  obtain ⟨f, cls, run, crit⟩ := realize hμ hL (two_lip q0 (by linarith : 0 < p) (by linarith))
  refine ⟨f, cls, fun z => ?_, fun x hx hr hne => ?_⟩
  · rw [crit]
    have q2 := sq_nonneg q
    constructor
    · intro h
      rcases le_total 0 z with hz | hz
      · rw [two_pos _ _ hz] at h
        have : (1 + q ^ 2 + 2 * q) * z = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      · rw [two_neg _ _ hz] at h
        have : (1 + q ^ 2 - p * q) * z = 0 := by linarith
        refine (mul_eq_zero.1 this).resolve_left ?_
        have : p * q < 1 := by nlinarith
        exact ne_of_gt (by linarith)
    · rintro rfl; simp [two]
  · obtain ⟨F, G⟩ := two_fails q0 q1 p34 hp hpq h3 (run x hx) hr hne
    refine ⟨F, fun hs => G ?_⟩
    rw [lam]; exact one_lt_pow₀ (uq' hs) (by norm_num)

/-- **Boundedness.** For `L/μ ≤ 9 + 4√5` every run is bounded, from any two starting values. -/
theorem runs_bounded {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (hκ : L / μ ≤ 9 + 4 * √5)
    {f : ℝ → ℝ} {x : ℕ → ℝ} (hf : InClass μ L f) (hx : IsRun μ L f x) :
    ∃ C, ∀ n, |x n| ≤ C := by
  obtain ⟨q0, q1, st, hm, sL, sμ⟩ := params hμ hL
  have hq := threshold_le hμ hL hκ
  set q := qq μ L with hqdef
  set γ := step μ L with hγ
  have dg : ∀ x, HasDerivAt (fun x => f x - μ / 2 * x ^ 2) (deriv f x - μ * x) x := by
    intro x
    refine ((hf.diff x).hasDerivAt.sub ((hasDerivAt_pow 2 x).const_mul (μ / 2))).congr_deriv ?_
    simp; ring
  have mono := hf.strong.monotoneOn_deriv (fun x _ => (dg x).differentiableAt)
  have lower : ∀ x y, x ≤ y → μ * (y - x) ≤ deriv f y - deriv f x := by
    intro x y hxy
    have := mono (mem_univ x) (mem_univ y) hxy
    rw [(dg x).deriv, (dg y).deriv] at this
    linarith
  have half : ∀ x y, y ≤ x → |((1 + q ^ 2) * x - γ * deriv f x)
      - ((1 + q ^ 2) * y - γ * deriv f y)| ≤ 2 * q * (x - y) := by
    intro x y hxy
    have l := mul_le_mul_of_nonneg_left (lower y x hxy) st.le
    have u := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf.smooth x y)) st.le
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at u
    rw [← mul_assoc, sμ] at l
    rw [← mul_assoc, sL] at u
    rw [abs_le]
    constructor <;> nlinarith
  exact bdd_core q0 q1 hq (h := fun x => (1 + q ^ 2) * x - γ * deriv f x)
    (x := x) (fun x y => by
      rcases le_total y x with hxy | hxy
      · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact half x y hxy
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact half y x hxy)
    (fun n => by rw [hx n, hm]; ring)
end
end OAMD.HeavyBallFarStarts
