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
# Polyak's heavy ball from rest in one dimension

With `q = (√L - √μ)/(√L + √μ)` and `h x = (1 + q²) x - γ f' x` the method reads
`x (n+2) = h (x (n+1)) - q² x n`, and `f` is in the class iff `h` has slopes in `[-2q, 2q]`.

* `fails_from_rest`: for `L/μ ≥ 9 + 4√5` some run from rest approaches a three-cycle.
* `converges`: for `L/μ < 9 + 4√5` every run converges to a zero of `f'`.
* `rest_convergence_iff`: the resulting equivalence for runs from rest.
-/

open Filter Topology Set

namespace OAMD.HeavyBallRest
noncomputable section

/-! ### Piecewise linear functions with four kinks -/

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

lemma parts_sum {a b c d : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (x : ℝ) :
    lo a x + mid a b x + mid b c x + mid c d x + hi d x = x - a := by
  rcases le_total x a with h | h
  · rw [lo_of_le h, mid_of_le h, mid_of_le (h.trans h1), mid_of_le (h.trans (h1.trans h2)),
      hi_of_le (h.trans (h1.trans (h2.trans h3)))]; ring
  rcases le_total x b with h' | h'
  · rw [lo_of_ge h, mid_of_mem h h', mid_of_le h', mid_of_le (h'.trans h2),
      hi_of_le (h'.trans (h2.trans h3))]; ring
  rcases le_total x c with h'' | h''
  · rw [lo_of_ge h, mid_of_ge h1 h', mid_of_mem h' h'', mid_of_le h'',
      hi_of_le (h''.trans h3)]; ring
  rcases le_total x d with h4 | h4
  · rw [lo_of_ge h, mid_of_ge h1 h', mid_of_ge h2 h'', mid_of_mem h'' h4, hi_of_le h4]; ring
  · rw [lo_of_ge h, mid_of_ge h1 h', mid_of_ge h2 h'', mid_of_ge h3 h4, hi_of_ge h4]; ring

/-- Piecewise linear, value `v` at `a`, slopes `s₀,…,s₄` on the five pieces cut by `a ≤ b ≤ c ≤ d`. -/
def pl (a b c d v s0 s1 s2 s3 s4 x : ℝ) : ℝ :=
  v + s0 * lo a x + s1 * mid a b x + s2 * mid b c x + s3 * mid c d x + s4 * hi d x

lemma smul_bound {K s u : ℝ} (hs : |s| ≤ K) (hu : 0 ≤ u) : |s * u| ≤ K * u := by
  rw [abs_mul, abs_of_nonneg hu]; exact mul_le_mul_of_nonneg_right hs hu

lemma pl_lip {a b c d v s0 s1 s2 s3 s4 K : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    (k0 : |s0| ≤ K) (k1 : |s1| ≤ K) (k2 : |s2| ≤ K) (k3 : |s3| ≤ K) (k4 : |s4| ≤ K) (x y : ℝ) :
    |pl a b c d v s0 s1 s2 s3 s4 x - pl a b c d v s0 s1 s2 s3 s4 y| ≤ K * |x - y| := by
  wlog hxy : y ≤ x with H
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact H h1 h2 h3 k0 k1 k2 k3 k4 y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)]
  have e0 := smul_bound k0 (sub_nonneg.2 (lo_mono a hxy))
  have e1 := smul_bound k1 (sub_nonneg.2 (mid_mono a b hxy))
  have e2 := smul_bound k2 (sub_nonneg.2 (mid_mono b c hxy))
  have e3 := smul_bound k3 (sub_nonneg.2 (mid_mono c d hxy))
  have e4 := smul_bound k4 (sub_nonneg.2 (hi_mono d hxy))
  have sx := parts_sum h1 h2 h3 x
  have sy := parts_sum h1 h2 h3 y
  rw [abs_le] at *
  have key : K * (x - y) = K * (lo a x - lo a y) + K * (mid a b x - mid a b y)
      + K * (mid b c x - mid b c y) + K * (mid c d x - mid c d y) + K * (hi d x - hi d y) := by
    have : x - y = (lo a x - lo a y) + (mid a b x - mid a b y) + (mid b c x - mid b c y)
      + (mid c d x - mid c d y) + (hi d x - hi d y) := by linarith
    rw [this]; ring
  unfold pl
  constructor <;> nlinarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-! ### The orbit -/

/-- Orbit: `X 0 = X 1` (start at rest), then a perturbed three-cycle with ratio `θ = q³/2`. -/
def orb (q : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then q * (q + 2) + 12 else
  if n % 3 = 1 then q * (q + 2) + 12 * (q ^ 3 / 2) ^ (n / 3) else
  if n % 3 = 2 then -(1 - q ^ 2) - (6 * q + (1 - q ^ 2)) * (q ^ 3 / 2) ^ (n / 3) else
  -(q * (1 - q ^ 2) / 2) * (q ^ 3 / 2) ^ (n / 3 - 1)

lemma orb0 (q : ℝ) : orb q 0 = q * (q + 2) + 12 := by simp [orb]
lemma orb1 (q : ℝ) (k : ℕ) : orb q (3 * k + 1) = q * (q + 2) + 12 * (q ^ 3 / 2) ^ k := by
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : (3 * k + 1) / 3 = k := by omega
  simp [orb, h1, h2]
lemma orb2 (q : ℝ) (k : ℕ) :
    orb q (3 * k + 2) = -(1 - q ^ 2) - (6 * q + (1 - q ^ 2)) * (q ^ 3 / 2) ^ k := by
  have h1 : (3 * k + 2) % 3 = 2 := by omega
  have h2 : (3 * k + 2) / 3 = k := by omega
  simp [orb, h1, h2]
lemma orb3 (q : ℝ) (k : ℕ) :
    orb q (3 * k + 3) = -(q * (1 - q ^ 2) / 2) * (q ^ 3 / 2) ^ k := by
  have h1 : (3 * k + 3) % 3 = 0 := by omega
  have h2 : (3 * k + 3) / 3 = k + 1 := by omega
  simp [orb, h1, h2]

/-- The map `h` that drives the orbit. -/
def hh (q : ℝ) : ℝ → ℝ :=
  pl (-(1 - q ^ 2)) 0 (q * (q + 2)) (q * (q + 2) + 12 * (q ^ 3 / 2)) (q ^ 2 * (q * (q + 2)))
    (-((12 * q ^ 2 - q * (1 - q ^ 2) / 2) / (6 * q + (1 - q ^ 2))))
    (2 * q)
    (-((1 + 2 * q - q ^ 2 + q ^ 4) / (q * (q + 2))))
    (-((3 * q + (1 - q ^ 2)) / 6))
    ((q ^ 2 * (q * (q + 2) + 12) - (6 * q + (1 - q ^ 2)) + 2 * (3 * q + (1 - q ^ 2)) * (q ^ 3 / 2))
      / (12 * (1 - q ^ 3 / 2)))

lemma hh_lip {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hq : 1 ≤ q + q ^ 2) (x y : ℝ) :
    |hh q x - hh q y| ≤ 2 * q * |x - y| := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have t0 : 0 < q ^ 3 := by positivity
  have t1 : q ^ 3 < 1 := by nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) (sub_pos.2 h1)]
  have R0 : 0 < q * (q + 2) := by positivity
  refine pl_lip (by linarith) R0.le (by linarith) ?_ ?_ ?_ ?_ ?_ x y
  · have hd : 0 < 6 * q + (1 - q ^ 2) := by linarith
    rw [abs_neg, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith [mul_pos h0 b0, mul_pos h0 h0]
  · rw [abs_of_pos (by linarith)]
  · have hn : 0 < 1 + 2 * q - q ^ 2 + q ^ 4 := by nlinarith [pow_pos h0 4]
    rw [abs_neg, abs_div, abs_of_pos R0, abs_of_pos hn, div_le_iff₀ R0]
    have : 0 ≤ (q ^ 2 + q - 1) * (1 + 3 * q - q ^ 2) := by
      apply mul_nonneg <;> nlinarith
    nlinarith
  · have hn : 0 < 3 * q + (1 - q ^ 2) := by linarith
    rw [abs_neg, abs_div, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  · have hd : 0 < 12 * (1 - q ^ 3 / 2) := by linarith
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor
    · nlinarith [mul_pos h0 h0, mul_pos h0 t0, pow_pos h0 4, pow_pos h0 5, mul_pos t0 b0,
        mul_pos h0 (sub_pos.2 t1)]
    · have : 0 ≤ (1 - q) * (1 + 31 * q + 18 * q ^ 2 + 15 * q ^ 3 - q ^ 4) := by
        apply mul_nonneg (by linarith)
        nlinarith [mul_pos t0 (sub_pos.2 h1)]
      nlinarith

lemma orb_rec {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    orb q (n + 2) = hh q (orb q (n + 1)) - q ^ 2 * orb q n := by
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  have t0 : 0 < q ^ 3 := by positivity
  have t1 : q ^ 3 < 1 := by nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) (sub_pos.2 h1)]
  have R0 : 0 < q * (q + 2) := by positivity
  have hd : 0 < 6 * q + (1 - q ^ 2) := by linarith
  have T0 : 0 < q ^ 3 / 2 := by linarith
  have T1 : q ^ 3 / 2 < 1 := by linarith
  have hT : 1 - q ^ 3 / 2 ≠ 0 := by linarith
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · -- at the right point
    rcases k with _ | k
    · have e1 := orb1 q 0
      have e2 := orb2 q 0
      simp only [mul_zero, zero_add, pow_zero, mul_one] at e1 e2 ⊢
      rw [e1, e2, orb0]
      have g : q * (q + 2) + 12 * (q ^ 3 / 2) ≤ q * (q + 2) + 12 := by linarith
      rw [hh, pl, lo_of_ge (by linarith), mid_of_ge (by linarith) (by linarith),
        mid_of_ge R0.le (by linarith), mid_of_ge (by linarith) g, hi_of_ge g]
      have e : q * (q + 2) + 12 - (q * (q + 2) + 12 * (q ^ 3 / 2)) = 12 * (1 - q ^ 3 / 2) := by
        ring
      rw [e, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hT)]
      field_simp
      ring
    · have e0 : orb q (3 * (k + 1)) = _ := orb3 q k
      rw [e0, orb1, orb2]
      set T := (q ^ 3 / 2) ^ k with hTk
      have p0 : 0 < T := pow_pos T0 _
      have p1 : T ≤ 1 := pow_le_one₀ T0.le T1.le
      have ps : (q ^ 3 / 2) ^ (k + 1) = T * (q ^ 3 / 2) := pow_succ _ _
      rw [ps]
      have l1 : q * (q + 2) ≤ q * (q + 2) + 12 * (T * (q ^ 3 / 2)) := by
        have := mul_pos p0 T0; linarith
      have l2 : q * (q + 2) + 12 * (T * (q ^ 3 / 2)) ≤ q * (q + 2) + 12 * (q ^ 3 / 2) := by
        have := mul_le_mul_of_nonneg_right p1 T0.le; linarith
      rw [hh, pl, lo_of_ge (by linarith), mid_of_ge (by linarith) (by linarith),
        mid_of_ge R0.le (by linarith), mid_of_mem l1 l2, hi_of_le l2]
      field_simp
      ring
  · -- at the left point
    have e3 : orb q (3 * k + 1 + 2) = _ := orb3 q k
    have e2 : orb q (3 * k + 1 + 1) = _ := orb2 q k
    rw [e3, e2, orb1]
    set T := (q ^ 3 / 2) ^ k with hTk
    have p0 : 0 < T := pow_pos T0 _
    have l1 : -(1 - q ^ 2) - (6 * q + (1 - q ^ 2)) * T ≤ -(1 - q ^ 2) := by
      have := mul_pos hd p0; linarith
    rw [hh, pl, lo_of_le l1, mid_of_le l1, mid_of_le (by linarith), mid_of_le (by linarith),
      hi_of_le (by linarith)]
    field_simp
    ring
  · -- at the middle point
    have e4 : orb q (3 * k + 2 + 2) = _ := orb1 q (k + 1)
    have e3 : orb q (3 * k + 2 + 1) = _ := orb3 q k
    rw [e4, e3, orb2, pow_succ]
    set T := (q ^ 3 / 2) ^ k with hTk
    have p0 : 0 < T := pow_pos T0 _
    have p1 : T ≤ 1 := pow_le_one₀ T0.le T1.le
    have m0 : 0 < q * (1 - q ^ 2) / 2 := by positivity
    have l1 : -(q * (1 - q ^ 2) / 2) * T ≤ 0 := by nlinarith [mul_pos m0 p0]
    have l2 : -(1 - q ^ 2) ≤ -(q * (1 - q ^ 2) / 2) * T := by
      have a1 : (q * (1 - q ^ 2) / 2) * T ≤ (q * (1 - q ^ 2) / 2) * 1 :=
        mul_le_mul_of_nonneg_left p1 m0.le
      have a2 : q * (1 - q ^ 2) ≤ 1 * (1 - q ^ 2) := mul_le_mul_of_nonneg_right h1.le b0.le
      linarith
    rw [hh, pl, lo_of_ge l2, mid_of_mem l2 l1, mid_of_le l1, mid_of_le (by linarith),
      hi_of_le (by linarith)]
    ring

lemma orb_tendsto {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Tendsto (fun k => orb q (3 * k + 1)) atTop (𝓝 (q * (q + 2))) ∧
    Tendsto (fun k => orb q (3 * k + 2)) atTop (𝓝 (-(1 - q ^ 2))) ∧
    Tendsto (fun k => orb q (3 * k + 3)) atTop (𝓝 0) := by
  have t0 : 0 < q ^ 3 := by positivity
  have t1 : q ^ 3 < 1 := by nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) (sub_pos.2 h1)]
  have T : Tendsto (fun k : ℕ => (q ^ 3 / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [orb1]; simpa using (T.const_mul 12).const_add (q * (q + 2))
  · simp only [orb2]
    have h := (T.const_mul (6 * q + (1 - q ^ 2))).const_sub (-(1 - q ^ 2))
    rw [mul_zero, sub_zero] at h
    exact h
  · simp only [orb3]; simpa using T.const_mul (-(q * (1 - q ^ 2) / 2))


/-! ### Convergence below the threshold -/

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

/-- Convergence to the fixed point `0`, normalised form. -/
lemma conv0 {q : ℝ} (h0 : 0 < q) (hq : q + q ^ 2 < 1) {w : ℝ → ℝ}
    (hw : ∀ x y, |w x - w y| ≤ |x - y|) (w0 : w 0 = 0) {y : ℕ → ℝ}
    (hy : ∀ n, y (n + 2) + q ^ 2 * y n = 2 * q * w (y (n + 1))) :
    Tendsto y atTop (𝓝 0) := by
  have h1 : q < 1 := by nlinarith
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
  have η0 : 0 < η := by linarith
  have V0 : ∀ n, 0 ≤ V n := by
    intro n
    have a1 := Sq_ge h0 h1 (y n) (y (n + 1)) (y (n + 2))
    have a2 := interp hw hW (y (n + 1)) 0
    rw [W0, w0] at a2
    have a3 : F (y (n + 1)) ≤ y (n + 1) ^ 2 - w (y (n + 1)) ^ 2 := by simp only [F]; nlinarith
    rw [hy n] at a1
    have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 4 * q ^ 2)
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
  -- increments tend to zero
  have Vanti : Antitone V := antitone_nat_of_succ_le fun n => by
    have := Vd n
    have p : 0 ≤ 2 * q * η * (y (n + 2) - y (n + 1)) ^ 2 := by positivity
    linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto V atTop (𝓝 ℓ) :=
    ⟨_, tendsto_atTop_ciInf Vanti ⟨0, by rintro _ ⟨n, rfl⟩; exact V0 n⟩⟩
  have D0 : Tendsto (fun n => V n - V (n + 1)) atTop (𝓝 0) := by
    simpa using hℓ.sub (hℓ.comp (tendsto_add_atTop_nat 1))
  have dsq : Tendsto (fun n => (y (n + 2) - y (n + 1)) ^ 2) atTop (𝓝 0) := by
    have c0 : 0 < 2 * q * η := by positivity
    refine squeeze_zero (fun n => sq_nonneg _) (g := fun n => (V n - V (n + 1)) / (2 * q * η))
      (fun n => ?_) (by simpa using D0.div_const (2 * q * η))
    rw [le_div_iff₀ c0]; have := Vd n; nlinarith
  have dd : Tendsto (fun n => |y (n + 2) - y (n + 1)|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp dsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  have bd : ∀ n, (1 - q) ^ 2 * |y (n + 2)| ≤
      |y (n + 1 + 2) - y (n + 1 + 1)| + |y (n + 2) - y (n + 1)| := by
    intro n
    have e2 : y (n + 1 + 2) + q ^ 2 * y (n + 1) = 2 * q * w (y (n + 2)) := hy (n + 1)
    have e3 : y (n + 1 + 1) = y (n + 2) := rfl
    have hz := hw (y (n + 2)) 0
    rw [w0, sub_zero, sub_zero] at hz
    have k1 : (1 + q ^ 2) * |y (n + 2)| = |(1 + q ^ 2) * y (n + 2)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 + q ^ 2)]
    have k2 : (1 + q ^ 2) * y (n + 2) = 2 * q * w (y (n + 2))
        + (-(y (n + 1 + 2) - y (n + 1 + 1))) + q ^ 2 * (y (n + 2) - y (n + 1)) := by
      rw [e3]; linarith
    have k3 : |2 * q * w (y (n + 2))| ≤ 2 * q * |y (n + 2)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have k4 : |q ^ 2 * (y (n + 2) - y (n + 1))| ≤ 1 * |y (n + 2) - y (n + 1)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have k5 := abs_add_le (2 * q * w (y (n + 2)) + (-(y (n + 1 + 2) - y (n + 1 + 1))))
      (q ^ 2 * (y (n + 2) - y (n + 1)))
    have k6 := abs_add_le (2 * q * w (y (n + 2))) (-(y (n + 1 + 2) - y (n + 1 + 1)))
    rw [← k2, ← k1] at k5
    rw [abs_neg] at k6
    nlinarith
  have lim : Tendsto (fun n => |y (n + 2)|) atTop (𝓝 0) := by
    have c0 : 0 < (1 - q) ^ 2 := by have := sub_pos.2 h1; positivity
    refine squeeze_zero (fun n => abs_nonneg _)
      (g := fun n => (|y (n + 1 + 2) - y (n + 1 + 1)| + |y (n + 2) - y (n + 1)|) / (1 - q) ^ 2)
      (fun n => ?_) ?_
    · rw [le_div_iff₀ c0]; have := bd n; linarith
    · have := ((dd.comp (tendsto_add_atTop_nat 1)).add dd).div_const ((1 - q) ^ 2)
      simpa [Function.comp_def] using this
  exact (tendsto_add_atTop_iff_nat 2).1 ((tendsto_zero_iff_abs_tendsto_zero _).2 lim)


/-- Convergence for a general `2q`-Lipschitz map. -/
lemma conv_core {q : ℝ} (h0 : 0 < q) (hq : q + q ^ 2 < 1) {h : ℝ → ℝ}
    (hh : ∀ x y, |h x - h y| ≤ 2 * q * |x - y|) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = h (x (n + 1)) - q ^ 2 * x n) :
    ∃ z, h z = (1 + q ^ 2) * z ∧ Tendsto x atTop (𝓝 z) := by
  have h1 : q < 1 := by nlinarith
  have q2 : 0 < 2 * q := by linarith
  have hc : Continuous h := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * q).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ q2.le]; exact hh x y
  -- the fixed point
  obtain ⟨z, hz⟩ : ∃ z, (1 + q ^ 2) * z - h z = 0 := by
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
  refine ⟨z, by linarith, ?_⟩
  have key := conv0 h0 hq (w := fun y => (h (y + z) - h z) / (2 * q)) (y := fun n => x n - z)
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
  simpa using key.add_const z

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

/-- **Above the threshold** a run from rest approaches a three-cycle. -/
theorem fails_from_rest {μ L : ℝ} (hμ : 0 < μ) (hκ : 9 + 4 * √5 ≤ L / μ) :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ), InClass μ L f ∧ IsRun μ L f x ∧ x 1 = x 0 ∧
      ∃ a b c, a < b ∧ b < c ∧ Tendsto (fun k => x (3 * k + 1)) atTop (𝓝 c) ∧
        Tendsto (fun k => x (3 * k + 2)) atTop (𝓝 a) ∧
        Tendsto (fun k => x (3 * k + 3)) atTop (𝓝 b) := by
  have hL : μ < L := by
    have : (1:ℝ) < L / μ := by have := Real.sqrt_nonneg 5; linarith
    rwa [one_lt_div hμ] at this
  obtain ⟨q0, q1, st, hm, sL, sμ⟩ := params hμ hL
  have hq : 1 ≤ qq μ L + qq μ L ^ 2 := by
    by_contra hc
    exact absurd ((threshold hμ hL).2 (not_le.1 hc)) (not_lt.2 hκ)
  set q := qq μ L with hqdef
  set γ := step μ L with hγ
  have lip := hh_lip q0 q1 hq
  have q2 : 0 < 2 * q := by linarith
  have hc : Continuous (hh q) := by
    refine (LipschitzWith.of_dist_le_mul (K := (2 * q).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ q2.le]; exact lip x y
  let g : ℝ → ℝ := fun x => ((1 + q ^ 2) * x - hh q x) / γ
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
    have e : g y - g x = ((1 + q ^ 2) * (y - x) - (hh q y - hh q x)) / γ := by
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
  obtain ⟨t1, t2, t3⟩ := orb_tendsto q0 q1
  have b0 : 0 < 1 - q ^ 2 := by nlinarith
  refine ⟨f, orb q, cls, ?_, ?_, -(1 - q ^ 2), 0, q * (q + 2), by linarith, by positivity,
    t1, t2, t3⟩
  · intro n
    rw [orb_rec q0 q1 n, df, hm, ← hγ]
    have : γ * g (orb q (n + 1)) = (1 + q ^ 2) * orb q (n + 1) - hh q (orb q (n + 1)) := by
      simp only [g]; field_simp
    rw [this]; ring
  · have := orb1 q 0
    simp only [mul_zero, zero_add, pow_zero, mul_one] at this
    rw [this, orb0]

/-- **Below the threshold** every run converges to the stationary point, from every start. -/
theorem converges {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (hκ : L / μ < 9 + 4 * √5)
    {f : ℝ → ℝ} {x : ℕ → ℝ} (hf : InClass μ L f) (hx : IsRun μ L f x) :
    ∃ z, deriv f z = 0 ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨q0, q1, st, hm, sL, sμ⟩ := params hμ hL
  have hq := (threshold hμ hL).1 hκ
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
  obtain ⟨z, hz, hlim⟩ := conv_core q0 hq (h := fun x => (1 + q ^ 2) * x - γ * deriv f x)
    (x := x) (fun x y => by
      rcases le_total y x with hxy | hxy
      · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact half x y hxy
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact half y x hxy)
    (fun n => by rw [hx n, hm]; ring)
  refine ⟨z, ?_, hlim⟩
  have : γ * deriv f z = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left st.ne'

/-- **Sharp threshold in one dimension, from rest.** -/
theorem rest_convergence_iff {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    (∀ (f : ℝ → ℝ) (x : ℕ → ℝ), InClass μ L f → IsRun μ L f x → x 1 = x 0 →
      ∃ z, Tendsto x atTop (𝓝 z)) ↔ L / μ < 9 + 4 * √5 := by
  constructor
  · intro H
    by_contra hc
    obtain ⟨f, x, hf, hx, hr, a, b, c, hab, hbc, t1, t2, -⟩ := fails_from_rest hμ (not_lt.1 hc)
    obtain ⟨z, hz⟩ := H f x hf hx hr
    have s1 : Tendsto (fun k : ℕ => 3 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have s2 : Tendsto (fun k : ℕ => 3 * k + 2) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    have e1 := tendsto_nhds_unique t1 (hz.comp s1)
    have e2 := tendsto_nhds_unique t2 (hz.comp s2)
    linarith
  · intro hκ f x hf hx _
    obtain ⟨z, -, hz⟩ := converges hμ hL hκ hf hx
    exact ⟨z, hz⟩

end
end OAMD.HeavyBallRest
