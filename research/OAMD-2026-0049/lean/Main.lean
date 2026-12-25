import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Eriksson's sharp residue bound for three-value critical points, in every even degree

`hom x n` is the complete homogeneous symmetric polynomial of degree `n` of the list `x`.
`Crit x i a b c L A B C` says that `x` has `A, B, C ≥ 1` entries equal to `a < b < c` and that
`h_{2k-1}(z,x) = L z` at the three values, where `2k = 2i+6`.

* `Crit.sharp`: `L (1/δ(a)+1/δ(b)+1/δ(c)) ≥ -(k-2)/(k-1)`, with equality iff `b = 0`
  (for `B ≤ 2k-2`, and for every `B` in degree six).
* `Crit.symmetric`: `b = 0` forces `a = -c` and `A = C`.
* `Crit.factor`: the determinant factor is at least `k/(2(k-1))` when `B = 1`.
* `critical`: unit critical lists satisfy `Crit` with `L = 2k h_{2k}(x)`.
* `Crit.saddle`: if `B = 1`, the second derivative along the sphere is negative in some direction.
* `vectorFails`: the explicit test vector `1 - (n+2k-2) e₀` fails for `n = 9`, `2k = 6`.

Sections 1-3 and most of 9 are adapted from the degree-six study OAMD-2026-0005.
-/

/-! ## 1. Complete homogeneous polynomials of a list -/

namespace OAMD.Hunter
noncomputable section

/-- Horner evaluation: `horner u n t = u 0 * t^n + ... + u n`. -/
def horner (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => u 0
  | n+1, t => t * horner u n t + u (n+1)

/-- The derivative of `horner u n` in `t`, written as a recursion. -/
def formalD (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => horner u n t + t * formalD u n t

/-- Complete homogeneous symmetric polynomials of a list: `hom (z::x) n = z * hom (z::x) (n-1) + hom x n`. -/
def hom : List ℝ → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | z :: xs => fun n => horner (hom xs) n z

/-- `poly x (2k-4) L t = h_{2k-1}(t, x) - L t`. Its zeros are the values allowed at a critical point. -/
def poly (xs : List ℝ) (m : ℕ) (L t : ℝ) := horner (hom xs) (m+3) t - L*t

/-- The derivative of `poly x m L` at `t`. -/
def delta (xs : List ℝ) (m : ℕ) (L t : ℝ) := formalD (hom xs) (m+3) t - L

/-- Adding the entry `z`: `h(t,x) - h(z,x) = (t-z) h(t,z,x)`, one degree lower on the right. -/
theorem peel (xs : List ℝ) (z t : ℝ) (n : ℕ) :
    horner (hom xs) (n+1) t =
    (t-z)*horner (hom (z::xs)) n t + hom (z::xs) (n+1) := by
  induction n with
  | zero => simp only [horner,hom]; ring
  | succ n ih =>
    rw [horner,ih,horner]
    have hz : hom (z::xs) (n+1+1) = z*hom (z::xs) (n+1)+hom xs (n+1+1) := rfl
    rw [hz]
    ring

theorem peelD (xs : List ℝ) (z t : ℝ) (n : ℕ) :
    formalD (hom xs) (n+1) t =
    horner (hom (z::xs)) n t + (t-z)*formalD (hom (z::xs)) n t := by
  induction n with
  | zero => simp only [formalD,horner,hom]; ring
  | succ n ih =>
    rw [formalD,ih,peel xs z t n,horner,formalD]
    ring

variable {xs : List ℝ} {m : ℕ} {a b c L A B C : ℝ}

/-! ## 2. Dividing by the three roots -/

/-- Three roots give `h₄(b,a,x) = L`, `H₃ = 0`, `H₄ = L` for the list enlarged by `a,b,c` (case `m = 2`). -/
theorem balances (ab : a < b) (bc : b < c)
    (ra : poly xs m L a = 0) (rb : poly xs m L b = 0) (rc : poly xs m L c = 0) :
    hom (b::a::xs) (m+2) = L ∧ hom (c::b::a::xs) (m+1) = 0 ∧
    hom (c::b::a::xs) (m+2) = L := by
  have step (t : ℝ) (at₁ : a < t) (rt : poly xs m L t = 0) :
      horner (hom (a::xs)) (m+2) t = L := by
    have pa : hom (a::xs) (m+3) - L*a = 0 := ra
    unfold poly at rt
    rw [peel xs a t (m+2)] at rt
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (t-a)*(horner (hom (a::xs)) (m+2) t-L) = 0 by
      linarith only [pa,rt])).resolve_left (sub_ne_zero.mpr at₁.ne')
  have hl : hom (b::a::xs) (m+2) = L := step b ab rb
  have hc := step c (ab.trans bc) rc
  rw [peel (a::xs) b c (m+1),hl] at hc
  have hz : hom (c::b::a::xs) (m+1) = 0 :=
    (mul_eq_zero.mp (show (c-b)*horner (hom (b::a::xs)) (m+1) c = 0 by
      linarith only [hc])).resolve_left (sub_ne_zero.mpr bc.ne')
  refine ⟨hl,hz,?_⟩
  change c*hom (c::b::a::xs) (m+1) + hom (b::a::xs) (m+2) = L
  rw [hz,hl,mul_zero,zero_add]

/-- The three slopes in factored form. -/
theorem rootSlopes (ab : a < b) (bc : b < c)
    (ra : poly xs m L a = 0) (rb : poly xs m L b = 0) (rc : poly xs m L c = 0) :
    delta xs m L a = (a-b)*(a-c)*hom (a::c::b::a::xs) m ∧
    delta xs m L b = (b-a)*(b-c)*hom (b::c::b::a::xs) m ∧
    delta xs m L c = (c-a)*(c-b)*hom (c::c::b::a::xs) m := by
  obtain ⟨hl,hz,_⟩ := balances ab bc ra rb rc
  have rule (t : ℝ) :
      delta xs m L t =
      ((t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b))*hom (t::c::b::a::xs) m +
      (t-a)*(t-b)*(t-c)*formalD (hom (c::b::a::xs)) m t := by
    unfold delta
    rw [peelD xs a t (m+2),peelD (a::xs) b t (m+1),peelD (b::a::xs) c t m,
        peel (a::xs) b t (m+1),peel (b::a::xs) c t m,hl,hz,
        show hom (t::c::b::a::xs) m = horner (hom (c::b::a::xs)) m t from rfl]
    ring
  rw [rule a,rule b,rule c]
  simp only [sub_self,mul_zero,zero_mul,zero_add,add_zero,and_self]

/-! ## 3. Block sums and the marked-variable identity -/

/-- The sum of `f` over the entries of a list. -/
def tally (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | z::xs => f z + tally f xs


/-- The list has `A` entries `a`, `B` entries `b` and `C` entries `c`, expressed by sums of all functions. -/
def blocks (xs : List ℝ) (a b c A B C : ℝ) :=
  ∀ f : ℝ → ℝ, tally f xs = A*f a + B*f b + C*f c

def term (ys : List ℝ) (n : ℕ) (t : ℝ) := t * horner (hom ys) n t

theorem insertSum (xs ys : List ℝ) (z : ℝ) (n : ℕ) :
    tally (term (z::ys) (n+1)) xs =
    tally (term ys (n+1)) xs + z*tally (term (z::ys) n) xs := by
  induction xs with
  | nil => simp only [tally,mul_zero,add_zero]
  | cons t xs ih =>
    simp only [tally,ih]
    unfold term
    rw [peel ys z t n,show horner (hom (z::ys)) (n+1) t =
      t * horner (hom (z::ys)) n t + hom (z::ys) (n+1) from rfl]
    ring

/-- `Σ z h_n(z, x) = (n+1) h_{n+1}(x)`, the sum running over the entries of `x`. -/
theorem eulerSum (xs : List ℝ) (n : ℕ) :
    tally (term xs n) xs = ((n:ℝ)+1)*hom xs (n+1) := by
  induction xs generalizing n with
  | nil => simp [tally,hom]
  | cons z xs ih =>
    induction n with
    | zero =>
      have one : hom (z::xs) 1 = z*hom xs 0 + hom xs 1 := rfl
      have eq : term (z::xs) 0 = term xs 0 := rfl
      rw [tally,eq,ih,one]
      simp only [term,horner,Nat.cast_zero]
      ring
    | succ n prev =>
      rw [tally] at prev
      rw [tally,insertSum,ih]
      have h : hom (z::xs) (n+1+1) = z*hom (z::xs) (n+1) + hom xs (n+1+1) := rfl
      have s : term (z::xs) (n+1) z =
          z*(term (z::xs) n z + hom (z::xs) (n+1)) := rfl
      rw [h,s,Nat.cast_succ]
      linarith only [congrArg (fun v => z*v) prev]

theorem repeated (xs : List ℝ) (z : ℝ) (n : ℕ) :
    formalD (hom xs) (n+1) z = horner (hom (z::xs)) n z := by
  rw [peelD xs z z n,sub_self,zero_mul,add_zero]

theorem start (x : List ℝ) : hom x 0 = 1 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem hornerDeriv (u : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => horner u n s) (formalD u n t) t := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have h := ((hasDerivAt_id' t).mul ih).add_const (u (n+1))
    simp only [one_mul] at h
    exact h

/-! ## 4. Hunter's positivity in every even degree -/

theorem hornerLimit (u : ℕ → ℝ) (n : ℕ) :
    Filter.Tendsto (fun t => horner u n t * (t⁻¹)^n) (Filter.cocompact ℝ) (nhds (u 0)) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    have inv : Filter.Tendsto (fun t : ℝ => t⁻¹) (Filter.cocompact ℝ) (nhds 0) :=
      Filter.tendsto_inv₀_cobounded.comp (by rw [Metric.cobounded_eq_cocompact]; exact Filter.tendsto_id)
    have h := ih.add ((inv.pow (n+1)).const_mul (u (n+1)))
    rw [zero_pow (Nat.succ_ne_zero n),mul_zero,add_zero] at h
    refine h.congr' ?_
    have away : ∀ᶠ t : ℝ in Filter.cocompact ℝ, t ≠ 0 := by
      have := (isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact
      filter_upwards [this] with t ht using ht
    filter_upwards [away] with t ht
    rw [horner,pow_succ]
    field_simp

theorem tallyNonneg {f : ℝ → ℝ} (h : ∀ z, 0 ≤ f z) (x : List ℝ) : 0 ≤ tally f x := by
  induction x with
  | nil => exact le_rfl
  | cons z x ih => exact add_nonneg (h z) ih

theorem tallySq {q : ℝ → ℝ} (h : ∀ z, 0 < q z) (x : List ℝ)
    (some : 0 < tally (fun z => z^2) x) : 0 < tally (fun z => z^2*q z) x := by
  induction x with
  | nil => exact some
  | cons z x ih =>
    have t : 0 ≤ tally (fun z => z^2*q z) x :=
      tallyNonneg (fun z => mul_nonneg (sq_nonneg z) (h z).le) x
    by_cases hz : z = 0
    · have s : 0 < tally (fun z => z^2) x := by
        change 0 < z^2 + tally (fun z => z^2) x at some
        rw [hz] at some
        linarith only [some]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg z) (h z).le) (ih s)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (h z)) t

theorem homZeros (x : List ℝ) (none : tally (fun z => z^2) x = 0) (n : ℕ) : hom x (n+1) = 0 := by
  induction x generalizing n with
  | nil => simp [hom]
  | cons z x ih =>
    change z^2 + tally (fun z => z^2) x = 0 at none
    have t := tallyNonneg (fun z => sq_nonneg z) x
    have hz : z = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [none,t,sq_nonneg z]
    have r := ih (by linarith only [none,t,sq_nonneg z]) n
    change z * horner (hom x) n z + hom x (n+1) = 0
    rw [hz,r]
    ring

/-- `h_{2j}(x) > 0` unless every entry vanishes. -/
theorem positive (j : ℕ) (x : List ℝ) (some : 0 < tally (fun z => z^2) x) : 0 < hom x (2*j) := by
  induction j generalizing x with
  | zero => rw [Nat.mul_zero,start]; exact one_pos
  | succ j ih =>
    cases x with
    | nil => exact absurd some (lt_irrefl _)
    | cons z x =>
      rcases (tallyNonneg (fun z => sq_nonneg z) x).eq_or_lt with none|more
      · have hz : z ≠ 0 := by
          rintro rfl
          change 0 < (0:ℝ)^2 + tally (fun z => z^2) x at some
          rw [← none] at some
          norm_num at some
        have all (n : ℕ) : hom (z::x) n = z^n := by
          induction n with
          | zero => rw [start,pow_zero]
          | succ n ihn =>
            change z * hom (z::x) n + hom x (n+1) = _
            rw [ihn,homZeros x none.symm]
            ring
        rw [all]
        exact (even_two_mul (j+1)).pow_pos hz
      · let g := fun t => horner (hom x) (2*j+2) t
        have cont : Continuous g := continuous_iff_continuousAt.mpr
          fun t => (hornerDeriv (hom x) (2*j+2) t).continuousAt
        have big : ∀ᶠ t in Filter.cocompact ℝ, g 0 ≤ g t := by
          have l := hornerLimit (hom x) (2*j+2)
          rw [start] at l
          have inv : Filter.Tendsto (fun t : ℝ => t⁻¹) (Filter.cocompact ℝ) (nhds 0) :=
            Filter.tendsto_inv₀_cobounded.comp
              (by rw [Metric.cobounded_eq_cocompact]; exact Filter.tendsto_id)
          have m := (inv.pow (2*j+2)).const_mul (g 0)
          rw [zero_pow (Nat.succ_ne_zero _),mul_zero] at m
          filter_upwards [l.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
            m.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t h1 h2
          have s : 0 ≤ (t⁻¹)^(2*j+2) := (show Even (2*j+2) from ⟨j+1,by ring⟩).pow_nonneg _
          by_contra! bad
          have := mul_le_mul_of_nonneg_right bad.le s
          linarith only [this,h1,h2]
        obtain ⟨r,low⟩ := cont.exists_forall_le' 0 big
        have flat : formalD (hom x) (2*j+2) r = 0 :=
          IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall low)
            (hornerDeriv (hom x) (2*j+2) r)
        rw [repeated] at flat
        have zero : hom (r::r::x) (2*j+1) = 0 := flat
        have step : hom (r::r::x) (2*j+2) = g r := by
          change r * hom (r::r::x) (2*j+1) + hom (r::x) (2*j+2) = _
          rw [zero,mul_zero,zero_add]
          rfl
        have e := eulerSum (r::r::x) (2*j+1)
        have sq : term (r::r::x) (2*j+1) = fun z => z^2 * hom (z::r::r::x) (2*j) := by
          funext z
          change z*(z*hom (z::r::r::x) (2*j) + hom (r::r::x) (2*j+1)) = _
          rw [zero]
          ring
        have more' : 0 < tally (fun z => z^2) (r::r::x) := by
          change 0 < r^2 + (r^2 + tally (fun z => z^2) x)
          positivity
        have pos := tallySq (q := fun z => hom (z::r::r::x) (2*j))
          (fun z => ih (z::r::r::x) (add_pos_of_nonneg_of_pos (sq_nonneg z) more')) _ more'
        rw [← sq,e,step] at pos
        have gr : 0 < g r := pos_of_mul_pos_right pos (by positivity)
        exact gr.trans_le (low z)

/-! ## 5. Critical lists with three values -/

/-- A list with three values `a < b < c`, multiplicities `A, B, C ≥ 1`, whose entries satisfy
`h_{2k-1}(z, x) = L z`, where `2k = 2i+6`. -/
structure Crit (x : List ℝ) (i : ℕ) (a b c L : ℝ) (A B C : ℕ) : Prop where
  freq : blocks x a b c A B C
  hA : 1 ≤ A
  hB : 1 ≤ B
  hC : 1 ≤ C
  ab : a < b
  bc : b < c
  ra : poly x (2*i+2) L a = 0
  rb : poly x (2*i+2) L b = 0
  rc : poly x (2*i+2) L c = 0

variable {x : List ℝ} {i : ℕ} {a b c L : ℝ} {A B C : ℕ}

/-- `h_{2k-4}(t, y)`, where `y` is `x` with one more copy of each value. -/
def quot (x : List ℝ) (i : ℕ) (a b c t : ℝ) := hom (t::c::b::a::x) (2*i+2)

def mean (a b c : ℝ) (A B C : ℕ) : ℝ := A*a+B*b+C*c

namespace Crit

theorem weights (k : Crit x i a b c L A B C) (n : ℕ) :
    (A+1:ℝ)*term (c::b::a::x) n a + (B+1:ℝ)*term (c::b::a::x) n b +
      (C+1:ℝ)*term (c::b::a::x) n c = ((n:ℝ)+1)*hom (c::b::a::x) (n+1) := by
  rw [← eulerSum]
  change _ = term _ n c + (term _ n b + (term _ n a + tally (term _ n) x))
  rw [k.freq]
  ring

theorem somewhere (k : Crit x i a b c L A B C) (t : ℝ) :
    0 < tally (fun z => z^2) (t::c::b::a::x) := by
  have h := tallyNonneg (fun z => sq_nonneg z) x
  have p : 0 < c^2+b^2 := by
    by_cases hz : b = 0
    · have : 0 < c := by linarith only [k.bc,hz]
      positivity
    · positivity
  change 0 < t^2 + (c^2 + (b^2 + (a^2 + tally (fun z => z^2) x)))
  linarith only [p,h,sq_nonneg t,sq_nonneg a]

theorem quotPos (k : Crit x i a b c L A B C) (t : ℝ) : 0 < quot x i a b c t :=
  positive (i+1) _ (k.somewhere t)

theorem vanish (k : Crit x i a b c L A B C) : hom (c::b::a::x) (2*i+3) = 0 :=
  (balances k.ab k.bc k.ra k.rb k.rc).2.1

theorem multiplier (k : Crit x i a b c L A B C) : 0 < L := by
  have h := (balances k.ab k.bc k.ra k.rb k.rc).2.2
  rw [← h]
  refine positive (i+2) _ ?_
  have := k.somewhere 0
  change 0 < (0:ℝ)^2 + tally (fun z => z^2) (c::b::a::x) at this
  linarith only [this]

theorem slopes (k : Crit x i a b c L A B C) :
    delta x (2*i+2) L a = (a-b)*(a-c)*quot x i a b c a ∧
    delta x (2*i+2) L b = (b-a)*(b-c)*quot x i a b c b ∧
    delta x (2*i+2) L c = (c-a)*(c-b)*quot x i a b c c :=
  rootSlopes k.ab k.bc k.ra k.rb k.rc

theorem signs (k : Crit x i a b c L A B C) :
    0 < delta x (2*i+2) L a ∧ delta x (2*i+2) L b < 0 ∧ 0 < delta x (2*i+2) L c := by
  obtain ⟨da,db,dc⟩ := k.slopes
  have ab := k.ab
  have bc := k.bc
  have ac := ab.trans bc
  rw [da,db,dc]
  exact ⟨mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr ac)) (k.quotPos a),
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr bc)) (k.quotPos b),
    mul_pos (mul_pos (sub_pos.mpr ac) (sub_pos.mpr bc)) (k.quotPos c)⟩

theorem distinct {m : ℕ} {z t : ℝ} (neq : t ≠ z) (rz : poly x m L z = 0) (rt : poly x m L t = 0) :
    term (z::x) (m+2) t = t*L := by
  have pz : hom (z::x) (m+3) - L*z = 0 := rz
  unfold poly at rt
  rw [peel x z t (m+2)] at rt
  have h := (mul_eq_zero.mp (show (t-z)*(horner (hom (z::x)) (m+2) t-L) = 0 by
      linarith only [pz,rt])).resolve_left (sub_ne_zero.mpr neq)
  unfold term
  rw [sub_eq_zero.mp h]

theorem same (x : List ℝ) (m : ℕ) (L z : ℝ) :
    term (z::x) (m+2) z = z*(delta x m L z+L) := by
  unfold term delta
  rw [repeated x z (m+2),sub_add_cancel]

/-- Eriksson's formula for the slopes: `(n_z+1) z δ(z) = L((2k-2) z - h₁(x))`. -/
theorem slopeLaw (k : Crit x i a b c L A B C) :
    (A+1:ℝ)*a*delta x (2*i+2) L a = L*((2*i+4)*a-mean a b c A B C) ∧
    (B+1:ℝ)*b*delta x (2*i+2) L b = L*((2*i+4)*b-mean a b c A B C) ∧
    (C+1:ℝ)*c*delta x (2*i+2) L c = L*((2*i+4)*c-mean a b c A B C) := by
  have law (t : ℝ) (rt : poly x (2*i+2) L t = 0) :
      term (t::x) (2*i+2+2) t + (A * term (t::x) (2*i+2+2) a + B * term (t::x) (2*i+2+2) b +
        C * term (t::x) (2*i+2+2) c) = (2*i+5)*(L*t) := by
    have h := eulerSum (t::x) (2*i+2+2)
    have e : hom (t::x) (2*i+2+2+1) = L*t := sub_eq_zero.mp rt
    rw [tally,k.freq,e] at h
    push_cast at h
    linarith only [h]
  have ab := k.ab
  have bc := k.bc
  have ac := ab.trans bc
  unfold mean
  refine ⟨?_,?_,?_⟩
  · have h := law a k.ra
    rw [same x _ L a,distinct ab.ne' k.ra k.rb,distinct ac.ne' k.ra k.rc] at h
    linarith only [h]
  · have h := law b k.rb
    rw [same x _ L b,distinct ab.ne k.rb k.ra,distinct bc.ne' k.rb k.rc] at h
    linarith only [h]
  · have h := law c k.rc
    rw [same x _ L c,distinct ac.ne k.rc k.ra,distinct bc.ne k.rc k.rb] at h
    linarith only [h]

/-- The cubic `C(t)`. -/
def cubic (i : ℕ) (a b c : ℝ) (A B C : ℕ) (t : ℝ) : ℝ :=
  (2*i+2)*((t-a)*(t-b)*(t-c)) - (A+1)*a*((t-b)*(t-c)) - (B+1)*b*((t-a)*(t-c)) -
    (C+1)*c*((t-a)*(t-b))

theorem balance (k : Crit x i a b c L A B C) (t : ℝ) :
    t*formalD (hom (c::b::a::x)) (2*i+2) t + ((A+1)*a*horner (hom (t::c::b::a::x)) (2*i+1) a +
      (B+1)*b*horner (hom (t::c::b::a::x)) (2*i+1) b +
      (C+1)*c*horner (hom (t::c::b::a::x)) (2*i+1) c) = (2*i+2)*quot x i a b c t := by
  have h := eulerSum (t::c::b::a::x) (2*i+1)
  rw [repeated]
  change term _ (2*i+1) t + (term _ (2*i+1) c + (term _ (2*i+1) b +
    (term _ (2*i+1) a + tally (term _ (2*i+1)) x))) = _ at h
  rw [k.freq] at h
  unfold term at h
  push_cast at h
  unfold quot
  change _ = (2*(i:ℝ)+2)*hom (t::c::b::a::x) (2*i+1+1)
  linarith only [h]

/-- The first order differential equation for `Q`. -/
theorem flow (k : Crit x i a b c L A B C) (t : ℝ) :
    t*((t-a)*(t-b)*(t-c))*formalD (hom (c::b::a::x)) (2*i+2) t =
      quot x i a b c t*cubic i a b c A B C t + L*((2*i+4)*t-mean a b c A B C) := by
  have bal := k.balance t
  have diff (z : ℝ) : quot x i a b c z =
      (z-t)*horner (hom (t::c::b::a::x)) (2*i+1) z + quot x i a b c t :=
    peel (c::b::a::x) t z (2*i+1)
  obtain ⟨la,lb,lc⟩ := k.slopeLaw
  obtain ⟨da,db,dc⟩ := k.slopes
  rw [da] at la
  rw [db] at lb
  rw [dc] at lc
  have ea := diff a
  have eb := diff b
  have ec := diff c
  generalize horner (hom (t::c::b::a::x)) (2*i+1) a = ha at *
  generalize horner (hom (t::c::b::a::x)) (2*i+1) b = hb at *
  generalize horner (hom (t::c::b::a::x)) (2*i+1) c = hc at *
  generalize quot x i a b c a = qa at *
  generalize quot x i a b c b = qb at *
  generalize quot x i a b c c = qc at *
  generalize quot x i a b c t = q at *
  generalize formalD (hom (c::b::a::x)) (2*i+2) t = q' at *
  generalize mean a b c A B C = s at *
  have ab := sub_ne_zero.mpr k.ab.ne
  have bc := sub_ne_zero.mpr k.bc.ne
  have ac := sub_ne_zero.mpr (k.ab.trans k.bc).ne
  have lagrange : (A+1)*a*((t-b)*(t-c))*qa+(B+1)*b*((t-a)*(t-c))*qb+(C+1)*c*((t-a)*(t-b))*qc
      = L*((2*i+4)*t-s) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ab bc) ac)
    linear_combination ((t-b)*(t-c)*(b-c))*la - ((t-a)*(t-c)*(a-c))*lb + ((t-a)*(t-b)*(a-b))*lc
  unfold cubic
  linear_combination ((t-a)*(t-b)*(t-c))*bal + lagrange - (A+1)*a*((t-b)*(t-c))*ea
    - (B+1)*b*((t-a)*(t-c))*eb - (C+1)*c*((t-a)*(t-b))*ec

end Crit

/-! ## 6. Power sums and positivity of all `h_n` -/

theorem allPositive (k : Crit x i a b c L A B C)
    (p : ∀ e : ℕ, 0 < (A+1)*a^(e+1)+(B+1)*b^(e+1)+(C+1)*c^(e+1)) : False := by
  have aux (u : ℕ → ℝ) (n e : ℕ) (h : ∀ r ≤ n, 0 < u r) :
      0 < (A+1)*(a^(e+1)*horner u n a)+(B+1)*(b^(e+1)*horner u n b)+
        (C+1)*(c^(e+1)*horner u n c) := by
    induction n generalizing e with
    | zero =>
      have := mul_pos (p e) (h 0 le_rfl)
      simp only [horner]
      linarith only [this]
    | succ n ih =>
      have h1 := ih (e+1) (fun r hr => h r (Nat.le_succ_of_le hr))
      have h2 := mul_pos (p e) (h (n+1) le_rfl)
      simp only [horner]
      ring_nf at h1 h2 ⊢
      linarith only [h1,h2]
  have all (n : ℕ) : 0 < hom (c::b::a::x) n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [start]; exact one_pos
      | succ n =>
        have h := aux (hom (c::b::a::x)) n 0 (fun r hr => ih r (Nat.lt_succ_of_le hr))
        have e := k.weights n
        unfold term at e
        simp only [zero_add,pow_one] at h
        rw [e] at h
        exact pos_of_mul_pos_right h (by positivity)
  have := all (2*i+3)
  rw [k.vanish] at this
  exact lt_irrefl _ this

/-! ## 7. The sharp inequality when `h₁(x) > 0` -/

theorem tail {a c : ℝ} {A C : ℕ} (ha : a < 0) (ac : -a ≤ c)
    (h : 0 < (A+1)*a+(C+1)*c) (e : ℕ) : 0 < (A+1)*a^(e+1)+(C+1)*c^(e+1) := by
  have p : 0 < -a := neg_pos.mpr ha
  have cp : 0 < c := p.trans_le ac
  have low : -(-a)^(e+1) ≤ a^(e+1) := by
    have := neg_abs_le (a^(e+1))
    rwa [abs_pow,abs_of_neg ha] at this
  have h1 := mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ A+1)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le ac e) cp.le) (by positivity : (0:ℝ) ≤ C+1)
  have h3 := mul_pos (pow_pos p e) h
  rw [pow_succ] at h1 ⊢
  rw [pow_succ c]
  rw [pow_succ] at h1
  linarith only [h1,h2,h3]

namespace Crit
variable {x : List ℝ} {i : ℕ} {a b c L : ℝ} {A B C : ℕ}

theorem order (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C) :
    a < 0 ∧ 0 < b ∧ (2*i+4)*b < mean a b c A B C ∧ mean a b c A B C < (2*i+4)*c := by
  obtain ⟨la,lb,lc⟩ := k.slopeLaw
  obtain ⟨pa,pb,pc⟩ := k.signs
  have hl := k.multiplier
  have bp : 0 < b := by
    by_contra! nb
    have h1 : 0 ≤ (B+1:ℝ)*b*delta x (2*i+2) L b :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) nb) pb.le
    have h2 : (2*(i:ℝ)+4)*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) nb
    have h3 := mul_neg_of_pos_of_neg hl (show (2*(i:ℝ)+4)*b-mean a b c A B C < 0 by linarith only [h2,hs])
    linarith only [h1,h3,lb]
  have cp := bp.trans k.bc
  refine ⟨?_,bp,?_,?_⟩
  · by_contra! na
    refine allPositive k (fun e => ?_)
    have h1 : 0 ≤ (A+1:ℝ)*a^(e+1) := by positivity
    have h2 : 0 < (B+1:ℝ)*b^(e+1) := by positivity
    have h3 : 0 < (C+1:ℝ)*c^(e+1) := by positivity
    linarith only [h1,h2,h3]
  · have h := mul_neg_of_pos_of_neg (show 0 < (B+1:ℝ)*b by positivity) pb
    rw [lb] at h
    linarith only [(pos_iff_neg_of_mul_neg h).mp hl]
  · have h := mul_pos (show 0 < (C+1:ℝ)*c by positivity) pc
    rw [lc] at h
    linarith only [pos_of_mul_pos_right h hl.le]

theorem farther (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C)
    (few : B ≤ 2*i+4) : c < -a := by
  by_contra! ac
  obtain ⟨na,bp,mb,_⟩ := k.order hs
  have hb : (B:ℝ) ≤ 2*i+4 := by exact_mod_cast few
  have h1 := mul_le_mul_of_nonneg_right hb bp.le
  have h2 : 0 < (A+1)*a+(C+1)*c := by
    unfold mean at mb
    linarith only [h1,mb,ac]
  refine allPositive k (fun e => ?_)
  have h3 := tail na ac h2 e
  have h4 : 0 < (B+1:ℝ)*b^(e+1) := by positivity
  linarith only [h3,h4]

/-- The derivative of the cubic. -/
def slope3 (i : ℕ) (a b c : ℝ) (A B C : ℕ) (t : ℝ) : ℝ :=
  (2*i+2)*((t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b)) - (A+1)*a*((t-b)+(t-c)) -
    (B+1)*b*((t-a)+(t-c)) - (C+1)*c*((t-a)+(t-b))

theorem expand (i : ℕ) (a b c : ℝ) (A B C : ℕ) (r t : ℝ) (hr : (2*i+4)*r = mean a b c A B C) :
    cubic i a b c A B C t - slope3 i a b c A B C r*(t-r) =
      cubic i a b c A B C r + (t-r)^2*((2*i+2)*t+2*i*r-(2*i+3)*(a+b+c)) := by
  unfold mean at hr
  unfold cubic slope3
  linear_combination ((t-r)^2)*hr

/-- A function with equal end values cannot increase on both sides of an interior point. -/
theorem rise {f f' : ℝ → ℝ} {b r c : ℝ} (br : b < r) (rc : r < c)
    (d : ∀ t ∈ Set.Icc b c, HasDerivAt f (f' t) t)
    (p : ∀ t ∈ Set.Ioo b c, t ≠ r → 0 < f' t) (e : f b = f c) : False := by
  have cont : ∀ t ∈ Set.Icc b c, ContinuousWithinAt f (Set.Icc b c) t :=
    fun t ht => (d t ht).continuousAt.continuousWithinAt
  obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope f f' br
    (fun t ht => (d t ⟨ht.1,ht.2.trans rc.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => d t ⟨ht.1.le,(ht.2.trans rc).le⟩)
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope f f' rc
    (fun t ht => (d t ⟨br.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => d t ⟨(br.trans ht.1).le,ht.2.le⟩)
  have h1 := p s ⟨hs.1,hs.2.trans rc⟩ hs.2.ne
  have h2 := p u ⟨br.trans hu.1,hu.2⟩ hu.1.ne'
  rw [es] at h1
  rw [eu] at h2
  have h3 := (div_pos_iff_of_pos_right (sub_pos.mpr br)).mp h1
  have h4 := (div_pos_iff_of_pos_right (sub_pos.mpr rc)).mp h2
  linarith only [h3,h4,e]

/-- The weight `(t-a)^{A+1} (t-b)^{B+1} (c-t)^{C+1} t^{-e} (1 + κ Q(t))`. -/
def bump (x : List ℝ) (i : ℕ) (a b c : ℝ) (A B C : ℕ) (κ t : ℝ) : ℝ :=
  (t-a)^(A+1)*(t-b)^(B+1)*(c-t)^(C+1)*(1+κ*quot x i a b c t)*(t^(2*i+2+(A+B+C+3)))⁻¹

theorem bumpDeriv (k : Crit x i a b c L A B C) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bump x i a b c A B C κ)
      ((t-a)^A*(t-b)^B*(c-t)^C*(t^(2*i+2+(A+B+C+3)+1))⁻¹*
        (cubic i a b c A B C t - κ*(L*((2*i+4)*t-mean a b c A B C)))) t := by
  have d1 := ((hasDerivAt_id' t).sub_const a).pow (A+1)
  have d2 := ((hasDerivAt_id' t).sub_const b).pow (B+1)
  have d3 := ((hasDerivAt_id' t).const_sub c).pow (C+1)
  have d4 := ((hornerDeriv (hom (c::b::a::x)) (2*i+2) t).const_mul κ).const_add 1
  have d5 := (hasDerivAt_pow (2*i+2+(A+B+C+3)) t).inv (pow_ne_zero _ ht.ne')
  have d := (((d1.mul d2).mul d3).mul d4).mul d5
  have fl := k.flow t
  have q : horner (hom (c::b::a::x)) (2*i+2) t = quot x i a b c t := rfl
  refine (d.congr_deriv ?_)
  generalize formalD (hom (c::b::a::x)) (2*i+2) t = q' at *
  generalize quot x i a b c t = Q at *
  have key : κ*(L*((2*i+4)*t-mean a b c A B C)) =
      κ*(t*((t-a)*(t-b)*(t-c))*q' - Q*cubic i a b c A B C t) := by rw [fl]; ring
  rw [key]
  have e1 : A+1-1 = A := rfl
  have e2 : B+1-1 = B := rfl
  have e3 : C+1-1 = C := rfl
  have e4 : 2*i+2+(A+B+C+3)-1 = 2*i+2+(A+B+C+2) := rfl
  simp only [e1,e2,e3,e4,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,q]
  push_cast
  unfold cubic
  have hp : t^(2*i+2+(A+B+C+3)) = t^(2*i+2+(A+B+C+2))*t := pow_succ _ _
  have hq : t^(2*i+2+(A+B+C+3)+1) = t^(2*i+2+(A+B+C+2))*t*t := by rw [pow_succ,hp]
  rw [hq,hp]
  have hz : t^(2*i+2+(A+B+C+2)) ≠ 0 := pow_ne_zero _ ht.ne'
  generalize t^(2*i+2+(A+B+C+2)) = T at *
  have tz := ht.ne'
  rw [pow_succ (t-a),pow_succ (t-b),pow_succ (c-t)]
  generalize (t-a)^A = pa
  generalize (t-b)^B = pb
  generalize (c-t)^C = pc
  field_simp
  ring

/-- The decisive sign. -/
theorem cubicNeg (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C)
    (hi : 1 ≤ i) (few : B ≤ 2*i+4) {r : ℝ} (hr : (2*i+4)*r = mean a b c A B C) :
    cubic i a b c A B C r < 0 := by
  by_contra! bad
  obtain ⟨na,bp,mb,mc⟩ := k.order hs
  have far := k.farther hs few
  have hl := k.multiplier
  have mp : (0:ℝ) < 2*i+4 := by positivity
  rw [← hr] at mb mc
  have br := lt_of_mul_lt_mul_left mb mp.le
  have rc := lt_of_mul_lt_mul_left mc mp.le
  let κ := slope3 i a b c A B C r/(L*(2*i+4))
  refine rise (f := bump x i a b c A B C κ) br rc
    (fun t ht => k.bumpDeriv κ (bp.trans_le ht.1)) ?_ (by simp [bump])
  intro t ht ne
  have tp := bp.trans ht.1
  have h1 : κ*(L*((2*i+4)*t-mean a b c A B C)) = slope3 i a b c A B C r*(t-r) := by
    rw [← hr]
    unfold κ
    field_simp
  rw [h1,expand i a b c A B C r t hr]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have g : 0 < (2*i+2)*t+2*i*r-(2*i+3)*(a+b+c) := by
    have g1 := mul_pos (show (0:ℝ) < 2*i+2 by positivity) (sub_pos.mpr ht.1)
    have g2 := mul_pos (show (0:ℝ) < 2*i by linarith only [hi']) (sub_pos.mpr br)
    have g3 := mul_pos (show (0:ℝ) < 2*i+3 by positivity) (show 0 < -a-c by linarith only [far])
    have g4 := mul_pos (show (0:ℝ) < 2*i-1 by linarith only [hi']) bp
    linarith only [g1,g2,g3,g4]
  have sq : 0 < (t-r)^2 := by
    have := sub_ne_zero.mpr ne
    positivity
  have h2 := sub_pos.mpr (na.trans tp)
  have h3 := sub_pos.mpr ht.1
  have h4 := sub_pos.mpr ht.2
  have h5 := add_pos_of_nonneg_of_pos bad (mul_pos sq g)
  positivity

/-- The scaled residue sum through the cubic. -/
theorem residue (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C)
    {r : ℝ} (hr : (2*i+4)*r = mean a b c A B C) :
    L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) + ((i:ℝ)+1)/(i+2) =
      cubic i a b c A B C r/((2*i+4)*((r-a)*(r-b)*(r-c))) ∧ (r-a)*(r-b)*(r-c) < 0 := by
  obtain ⟨na,bp,mb,mc⟩ := k.order hs
  obtain ⟨la,lb,lc⟩ := k.slopeLaw
  obtain ⟨pa,pb,pc⟩ := k.signs
  have hl := k.multiplier
  have mp : (0:ℝ) < 2*i+4 := by positivity
  rw [← hr] at mb mc la lb lc hs
  have br := lt_of_mul_lt_mul_left mb mp.le
  have rc := lt_of_mul_lt_mul_left mc mp.le
  have rp : 0 < r := bp.trans br
  have ra := sub_pos.mpr (na.trans rp)
  have rb := sub_pos.mpr br
  have rc' := sub_neg.mpr rc
  have one {w z d : ℝ} (hd : d ≠ 0) (hz : r-z ≠ 0) (h : w*z*d = L*((2*i+4)*z-(2*i+4)*r)) :
      L*(1/d) = -(w*z)/((2*i+4)*(r-z)) := by
    field_simp
    linear_combination h
  refine ⟨?_,mul_neg_of_pos_of_neg (mul_pos ra rb) rc'⟩
  rw [mul_add,mul_add,one pa.ne' ra.ne' la,one pb.ne rb.ne' lb,one pc.ne' rc'.ne lc]
  have h1 := ra.ne'
  have h2 := rb.ne'
  have h3 := rc'.ne
  have h4 : (i:ℝ)+2 ≠ 0 := by positivity
  have h5 : (2*i+4:ℝ) = 2*(i+2) := by ring
  unfold cubic
  rw [h5]
  field_simp
  ring

/-- The same number through `Q'`, by the differential equation at `r = h₁(x)/(2k-2)`. -/
theorem residueQ (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C)
    {r : ℝ} (hr : (2*i+4)*r = mean a b c A B C) :
    L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) + ((i:ℝ)+1)/(i+2) =
      r*formalD (hom (c::b::a::x)) (2*i+2) r/((2*i+4)*quot x i a b c r) := by
  obtain ⟨e,n⟩ := k.residue hs hr
  have f := k.flow r
  have q := (k.quotPos r).ne'
  have mp : (2*i+4:ℝ) ≠ 0 := by positivity
  rw [hr,sub_self,mul_zero,add_zero] at f
  rw [e,div_eq_div_iff (mul_ne_zero mp n.ne) (mul_ne_zero mp q)]
  linear_combination -(2*i+4:ℝ)*f

/-- Degree six: `h₁(y) ≥ 0`, for every middle multiplicity. Otherwise `h₃(y) = 0` would make the third
power sum of `y` positive, hence `c > |a|`, hence `h₁(y) = h₁(x)+a+b+c > 0`. -/
theorem firstNonneg (k : Crit x 0 a b c L A B C) (hs : 0 < mean a b c A B C) :
    0 ≤ hom (c::b::a::x) 1 := by
  obtain ⟨na,bp,_,_⟩ := k.order hs
  have cp := bp.trans k.bc
  have h0 : hom (c::b::a::x) 0 = 1 := start _
  have h3 : hom (c::b::a::x) 3 = 0 := k.vanish
  have w0 := k.weights 0
  have w1 := k.weights 1
  have w2 := k.weights 2
  norm_num only [term,horner,h0,h3] at w0 w1 w2
  by_contra! neg
  set u := hom (c::b::a::x) 1
  set v := hom (c::b::a::x) 2
  have hu : (A+1)*a+(B+1)*b+(C+1)*c = u := by linarith only [w0]
  have p2 : 0 < (A+1)*a^2+(B+1)*b^2+(C+1)*c^2 := by positivity
  have hv : 2*v = u^2+((A+1)*a^2+(B+1)*b^2+(C+1)*c^2) := by
    linear_combination -w1 + u*hu
  have vp : 0 < v := by linarith only [hv,p2,sq_nonneg u]
  have p3 : (A+1)*a^3+(B+1)*b^3+(C+1)*c^3 =
      -u*(v+((A+1)*a^2+(B+1)*b^2+(C+1)*c^2)) := by
    linear_combination w2 - v*hu
  have p3' := mul_pos (neg_pos.mpr neg) (add_pos vp p2)
  rw [← p3] at p3'
  have far : -a < c := by
    by_contra! ca
    have ap := neg_pos.mpr na
    have s1 : b^2 ≤ (-a)^2 := pow_le_pow_left₀ bp.le (k.bc.le.trans ca) 2
    have s2 : c^2 ≤ (-a)^2 := pow_le_pow_left₀ cp.le ca 2
    have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ (B+1:ℝ)*b by positivity)
    have t2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ (C+1:ℝ)*c by positivity)
    have t3 := mul_neg_of_neg_of_pos neg (pow_pos ap 2)
    rw [← hu] at t3
    linarith only [t1,t2,t3,p3']
  unfold mean at hs
  linarith only [hu,neg,far,bp,hs]

/-- Strict inequality for `h₁(x) > 0`. -/
theorem strictRight (k : Crit x i a b c L A B C) (hs : 0 < mean a b c A B C)
    (few : i = 0 ∨ B ≤ 2*i+4) :
    -((i:ℝ)+1)/(i+2) <
      L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) := by
  have mp : (0:ℝ) < 2*i+4 := by positivity
  have hr : (2*i+4)*(mean a b c A B C/(2*i+4)) = mean a b c A B C := by field_simp
  rw [neg_div]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · have e := k.residueQ hs hr
    have u := k.firstNonneg hs
    have q := k.quotPos (mean a b c A B C/(2*((0:ℕ):ℝ)+4))
    have rp := div_pos hs mp
    generalize mean a b c A B C/(2*((0:ℕ):ℝ)+4) = r at *
    have d : formalD (hom (c::b::a::x)) (2*0+2) r = 2*r+hom (c::b::a::x) 1 := by
      change (r*hom (c::b::a::x) 0+hom (c::b::a::x) 1)+r*(hom (c::b::a::x) 0+r*0) = _
      rw [start]
      ring
    rw [d] at e
    have h : 0 < r*(2*r+hom (c::b::a::x) 1)/((2*((0:ℕ):ℝ)+4)*quot x 0 a b c r) := by positivity
    rw [← e] at h
    linarith only [h]
  · obtain ⟨e,n⟩ := k.residue hs hr
    have h := div_pos_of_neg_of_neg (k.cubicNeg hs hi (few.resolve_left hi.ne') hr)
      (mul_neg_of_pos_of_neg mp n)
    rw [← e] at h
    linarith only [h]

end Crit

/-! ## 8. Reflection, the case `h₁(x) = 0`, and the sharp bound -/

theorem tallyMap (f g : ℝ → ℝ) (x : List ℝ) : tally f (x.map g) = tally (fun z => f (g z)) x := by
  induction x with
  | nil => rfl
  | cons z x ih => simp only [List.map_cons,tally,ih]

theorem hornerNeg {u v : ℕ → ℝ} (h : ∀ n, v n = (-1)^n*u n) (n : ℕ) (t : ℝ) :
    horner v n (-t) = (-1)^n*horner u n t := by
  induction n with
  | zero => exact h 0
  | succ n ih => rw [horner,horner,ih,h,pow_succ]; ring

theorem formalNeg {u v : ℕ → ℝ} (h : ∀ n, v n = (-1)^n*u n) (n : ℕ) (t : ℝ) :
    formalD v n (-t) = -((-1)^n*formalD u n t) := by
  induction n with
  | zero => simp [formalD]
  | succ n ih => rw [formalD,formalD,ih,hornerNeg h,pow_succ]; ring

theorem homNeg (x : List ℝ) (n : ℕ) : hom (x.map (fun z => -z)) n = (-1)^n*hom x n := by
  induction x generalizing n with
  | nil => cases n <;> simp [hom]
  | cons z x ih => exact hornerNeg ih n z

theorem oddSign (i : ℕ) : (-1:ℝ)^(2*i+2+3) = -1 := (show Odd (2*i+2+3) from ⟨i+2,by ring⟩).neg_one_pow

theorem deltaNeg (x : List ℝ) (i : ℕ) (L t : ℝ) :
    delta (x.map (fun z => -z)) (2*i+2) L (-t) = delta x (2*i+2) L t := by
  unfold delta
  rw [formalNeg (homNeg x),oddSign]
  ring

theorem polyNeg (x : List ℝ) (i : ℕ) (L t : ℝ) :
    poly (x.map (fun z => -z)) (2*i+2) L (-t) = -poly x (2*i+2) L t := by
  unfold poly
  rw [hornerNeg (homNeg x),oddSign]
  ring

namespace Crit
variable {x : List ℝ} {i : ℕ} {a b c L : ℝ} {A B C : ℕ}

theorem reflect (k : Crit x i a b c L A B C) :
    Crit (x.map (fun z => -z)) i (-c) (-b) (-a) L C B A := by
  refine ⟨fun f => ?_,k.hC,k.hB,k.hA,neg_lt_neg k.bc,neg_lt_neg k.ab,?_,?_,?_⟩
  · rw [tallyMap,k.freq]
    ring
  · rw [polyNeg,k.rc,neg_zero]
  · rw [polyNeg,k.rb,neg_zero]
  · rw [polyNeg,k.ra,neg_zero]

theorem meanNeg (a b c : ℝ) (A B C : ℕ) : mean (-c) (-b) (-a) C B A = -mean a b c A B C := by
  unfold mean
  ring

theorem centre (k : Crit x i a b c L A B C) : mean a b c A B C = 0 ↔ b = 0 := by
  obtain ⟨_,lb,_⟩ := k.slopeLaw
  obtain ⟨_,pb,_⟩ := k.signs
  have hl := k.multiplier
  constructor
  · intro h
    rw [h] at lb
    have p : (B+1:ℝ)*delta x (2*i+2) L b - L*(2*i+4) < 0 := by
      have h1 := mul_neg_of_pos_of_neg (show (0:ℝ) < B+1 by positivity) pb
      have h2 : 0 < L*(2*i+4) := by positivity
      linarith only [h1,h2]
    exact (mul_eq_zero.mp (show b*((B+1:ℝ)*delta x (2*i+2) L b - L*(2*i+4)) = 0 by
      linear_combination lb)).resolve_right p.ne
  · intro h
    rw [h] at lb
    have : L*mean a 0 c A B C = 0 := by linarith only [lb]
    rw [h]
    exact (mul_eq_zero.mp this).resolve_left hl.ne'

/-- If the middle value vanishes, the configuration is symmetric. -/
theorem symmetric (k : Crit x i a b c L A B C) (hb : b = 0) : a = -c ∧ A = C := by
  have half {x : List ℝ} {a b c : ℝ} {A C : ℕ} (k : Crit x i a b c L A B C) (hb : b = 0) :
      c ≤ -a := by
    by_contra! ac
    have h := k.centre.mpr hb
    have na : a < 0 := hb ▸ k.ab
    subst hb
    unfold mean at h
    refine allPositive k (fun e => ?_)
    have h1 := tail na ac.le (A:=A) (C:=C) (by linarith only [h,ac]) e
    have h2 : (B+1:ℝ)*0^(e+1) = 0 := by rw [zero_pow (Nat.succ_ne_zero e),mul_zero]
    linarith only [h1,h2]
  have h1 := half k hb
  have h2 := half k.reflect (by rw [hb,neg_zero])
  have eq : a = -c := by linarith only [h1,h2]
  refine ⟨eq,?_⟩
  have h := k.centre.mpr hb
  unfold mean at h
  have cz : c ≠ 0 := (hb ▸ k.bc : 0 < c).ne'
  have : ((C:ℝ)-A)*c = 0 := by
    rw [eq,hb] at h
    linear_combination h
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right cz)).symm

/-- At `b = 0` the scaled residue sum equals `-(k-2)/(k-1)`. -/
theorem attained (k : Crit x i a b c L A B C) (hb : b = 0) :
    L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) =
      -((i:ℝ)+1)/(i+2) := by
  have hm := k.centre.mpr hb
  obtain ⟨la,_,lc⟩ := k.slopeLaw
  obtain ⟨da,db,dc⟩ := k.slopes
  obtain ⟨pa,pb,pc⟩ := k.signs
  have hl := k.multiplier
  have na : a < 0 := hb ▸ k.ab
  have cp : 0 < c := hb ▸ k.bc
  have bal := k.balance b
  have diff (z : ℝ) : quot x i a b c z =
      (z-b)*horner (hom (b::c::b::a::x)) (2*i+1) z + quot x i a b c b :=
    peel (c::b::a::x) b z (2*i+1)
  have ea := diff a
  have ec := diff c
  rw [hm] at la lc
  have xa : (A+1:ℝ)*delta x (2*i+2) L a = L*(2*i+4) := by
    apply mul_left_cancel₀ na.ne
    linear_combination la
  have xc : (C+1:ℝ)*delta x (2*i+2) L c = L*(2*i+4) := by
    apply mul_left_cancel₀ cp.ne'
    linear_combination lc
  generalize horner (hom (b::c::b::a::x)) (2*i+1) a = ha at *
  generalize horner (hom (b::c::b::a::x)) (2*i+1) c = hc at *
  generalize formalD (hom (c::b::a::x)) (2*i+2) b = q' at *
  generalize quot x i a b c a = qa at *
  generalize quot x i a b c b = qb at *
  generalize quot x i a b c c = qc at *
  subst hb
  have ac := sub_ne_zero.mpr (na.trans cp).ne
  have xb : ((A:ℝ)+C+2*i+4)*delta x (2*i+2) L 0 = -(L*(2*i+4)) := by
    rw [db]
    rw [da] at xa
    rw [dc] at xc
    apply mul_left_cancel₀ ac
    linear_combination (-(a-c)*a*c)*bal - (a-c)*a*c*((A:ℝ)+1)*ea - (a-c)*a*c*((C:ℝ)+1)*ec
      + c*xa - a*xc
  have hw : ((A:ℝ)+C+2*i+4) ≠ 0 := by positivity
  have h1 : (A+1:ℝ) ≠ 0 := by positivity
  have h2 : (C+1:ℝ) ≠ 0 := by positivity
  have h3 : (i:ℝ)+2 ≠ 0 := by positivity
  have inv {w d v : ℝ} (hd : d ≠ 0) (h : w*d = v) (hv : v ≠ 0) : 1/d = w/v := by
    field_simp
    linarith only [h]
  have hv : L*(2*i+4) ≠ 0 := by positivity
  rw [inv pa.ne' xa hv,inv pb.ne xb (neg_ne_zero.mpr hv),inv pc.ne' xc hv]
  have h4 : (2*i+4:ℝ) = 2*(i+2) := by ring
  rw [h4]
  have h5 := hl.ne'
  field_simp
  ring

/-- **The sharp residue bound in every even degree `2k = 2i+6`.** -/
theorem sharp (k : Crit x i a b c L A B C) (few : i = 0 ∨ B ≤ 2*i+4) :
    -((i:ℝ)+1)/(i+2) ≤
      L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) ∧
    (L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) =
      -((i:ℝ)+1)/(i+2) ↔ b = 0) := by
  rcases lt_trichotomy (mean a b c A B C) 0 with s|s|s
  · have h := k.reflect.strictRight (by rw [meanNeg]; exact neg_pos.mpr s) few
    rw [deltaNeg,deltaNeg,deltaNeg] at h
    have h' : -((i:ℝ)+1)/(i+2) <
        L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) := by
      linarith only [h]
    exact ⟨h'.le,fun e => absurd e h'.ne',fun e => absurd (k.centre.mpr e) s.ne⟩
  · have hb := k.centre.mp s
    have e := k.attained hb
    exact ⟨e.symm.le,fun _ => hb,fun _ => e⟩
  · have h := k.strictRight s few
    exact ⟨h.le,fun e => absurd e h.ne',fun e => absurd (k.centre.mpr e) s.ne'⟩

end Crit

/-! ## 9. Critical points on the sphere -/

theorem swapH (a b : ℝ) (w : List ℝ) :
    hom (a::b::w) = hom (b::a::w) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    change a*hom (a::b::w) i + (b*hom (b::w) i + hom w (i+1)) =
      b*hom (b::a::w) i + (a*hom (a::w) i + hom w (i+1))
    cases i with
    | zero =>
      change a*hom w 0 + (b*hom w 0 + hom w 1) = b*hom w 0 + (a*hom w 0 + hom w 1)
      ring
    | succ i =>
      rw [← ih]
      have p : hom (a::w) (i+1) = (a-b)*hom (a::b::w) i + hom (b::w) (i+1) := peel w b a i
      change a*(a*hom (a::b::w) i + hom (b::w) (i+1)) + _ =
        b*(a*hom (a::b::w) i + hom (b::w) (i+1)) + _
      rw [p]
      ring

abbrev PathData := List (ℝ × ℝ)

def base (w : PathData) := w.map Prod.fst

def line (w : PathData) (t : ℝ) := w.map (fun p => p.1 + t*p.2)

def dotV (w : PathData) (f : ℝ → ℝ) := (w.map (fun p => p.2 * f p.1)).sum

def mark (x : List ℝ) (n : ℕ) (z : ℝ) := hom (z::x) n

theorem zeroLine (w : PathData) : line w 0 = base w := by
  simp [line,base]

theorem dotStep (w : PathData) (a : ℝ) (x : List ℝ) (n : ℕ) :
    dotV w (mark (a::x) (n+1)) =
    a * dotV w (mark (a::x) n) + dotV w (mark x (n+1)) := by
  have step (z : ℝ) : mark (a::x) (n+1) z =
      a * mark (a::x) n z + mark x (n+1) z := by
    unfold mark
    rw [swapH z a]
    rfl
  induction w with
  | nil => simp [dotV]
  | cons p w ih =>
    simp only [dotV,List.map_cons,List.sum_cons] at ih ⊢
    rw [step,ih]
    ring

theorem velocity (w : PathData) (n : ℕ) :
    HasDerivAt (fun t => hom (line w t) (n+1)) (dotV w (mark (base w) n)) 0 := by
  induction w generalizing n with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0
    exact hasDerivAt_const _ _
  | cons p w tail =>
    have hp : HasDerivAt (fun t : ℝ => p.1 + t*p.2) p.2 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const p.2).const_add p.1)
    induction n with
    | zero =>
      have h := hp.add (tail 0)
      have e : (fun t => hom (line (p::w) t) 1) =
          (fun t : ℝ => p.1+t*p.2) + (fun t => hom (line w t) 1) := by
        funext t
        change (p.1+t*p.2)*hom (line (p::w) t) 0 + hom (line w t) 1 = _
        rw [start,mul_one]
        rfl
      rw [e]
      simpa [mark,start,dotV] using h
    | succ n ih =>
      have h := (hp.mul ih).add (tail (n+1))
      have e : dotV (p::w) (mark (base (p::w)) (n+1)) =
          p.2 * hom (base (p::w)) (n+1) +
          p.1 * dotV (p::w) (mark (base (p::w)) n) + dotV w (mark (base w) (n+1)) := by
        change p.2 * (p.1 * mark (p.1::base w) n p.1 + hom (p.1::base w) (n+1)) +
          dotV w (mark (p.1::base w) (n+1)) =
          p.2 * hom (p.1::base w) (n+1) +
          p.1 * (p.2 * mark (p.1::base w) n p.1 + dotV w (mark (p.1::base w) n)) + _
        rw [dotStep]
        ring
      rw [e]
      simp only [zeroLine,zero_mul,add_zero] at h
      exact h

theorem dotZero (w : PathData) (f : ℝ → ℝ) (L : ℝ)
    (h : tally (fun z => (f z - L*z)^2) (base w) = 0) :
    dotV w f = L * dotV w id := by
  have pos (x : List ℝ) : 0 ≤ tally (fun z => (f z - L*z)^2) x := by
    induction x with
    | nil => exact le_rfl
    | cons a x ih => exact add_nonneg (sq_nonneg _) ih
  induction w with
  | nil => simp [dotV]
  | cons p w ih =>
    change (f p.1 - L*p.1)^2 + tally (fun z => (f z - L*z)^2) (base w) = 0 at h
    have hz : (f p.1 - L*p.1)^2 = 0 := by linarith [pos (base w),sq_nonneg (f p.1 - L*p.1)]
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    change p.2 * f p.1 + dotV w f = L * (p.2*p.1 + dotV w id)
    rw [eq,ih (by linarith only [h,hz])]
    ring
theorem probe (x : List ℝ) (v f : ℝ → ℝ) :
    dotV (x.map (fun z => (z,v z))) f = tally (fun z => v z * f z) x := by
  induction x with
  | nil => rfl
  | cons z x ih =>
    simp only [List.map_cons,dotV,List.sum_cons,tally] at ih ⊢
    rw [ih]


/-- `x` is critical for `h_{n+1}` on its sphere: every tangent direction has zero derivative. -/
def Stationary (x : List ℝ) (n : ℕ) : Prop :=
  ∀ w : PathData, base w = x → dotV w id = 0 →
    HasDerivAt (fun t => hom (line w t) (n+1)) 0 0

/-- At a unit critical list the root equations hold with `L = 2k h_{2k}(x)`. -/
theorem forced {x : List ℝ} {a b c : ℝ} {A B C n : ℕ} (hx : blocks x a b c A B C)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (unit : (A:ℝ)*a^2+B*b^2+C*c^2 = 1)
    (stat : Stationary x n) :
    ∀ z, z = a ∨ z = b ∨ z = c → hom (z::x) n = (((n:ℝ)+1) * hom x (n+1))*z := by
  let L := ((n:ℝ)+1) * hom x (n+1)
  let g := mark x n
  let v := fun z => g z - L*z
  let w := x.map (fun z => (z,v z))
  have hw : base w = x := by simp [w,base,Function.comp_def]
  have e := eulerSum x n
  rw [hx] at e
  change A*(a*g a)+B*(b*g b)+C*(c*g c) = L at e
  have tang : A*(v a*a)+B*(v b*b)+C*(v c*c) = 0 := by
    unfold v
    linear_combination e - L*unit
  have ht : dotV w id = 0 := by
    unfold w
    rw [probe,hx]
    exact tang
  have hv := velocity w n
  rw [hw] at hv
  have hz : dotV w g = 0 := hv.unique (stat w hw ht)
  unfold w at hz
  rw [probe,hx] at hz
  have sq : A*(v a)^2 + B*(v b)^2 + C*(v c)^2 = 0 := by
    unfold v at hz tang ⊢
    linear_combination hz - L*tang
  have ap : (0:ℝ) < A := by exact_mod_cast ha
  have bp : (0:ℝ) < B := by exact_mod_cast hb
  have cp : (0:ℝ) < C := by exact_mod_cast hc
  have pa := mul_nonneg ap.le (sq_nonneg (v a))
  have pb := mul_nonneg bp.le (sq_nonneg (v b))
  have pc := mul_nonneg cp.le (sq_nonneg (v c))
  have ea := (mul_eq_zero.mp (show A*(v a)^2 = 0 by linarith only [sq,pa,pb,pc])).resolve_left ap.ne'
  have eb := (mul_eq_zero.mp (show B*(v b)^2 = 0 by linarith only [sq,pa,pb,pc])).resolve_left bp.ne'
  have ec := (mul_eq_zero.mp (show C*(v c)^2 = 0 by linarith only [sq,pa,pb,pc])).resolve_left cp.ne'
  rintro z (rfl|rfl|rfl)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ea)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp eb)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ec)

/-- Conversely the root equations give a critical list, for any multiplier. -/
theorem ofRoots {x : List ℝ} {n : ℕ} {L : ℝ} (h : ∀ z ∈ x, hom (z::x) n = L*z) : Stationary x n := by
  intro w hw ht
  have v := velocity w n
  rw [hw] at v
  have e : ∀ u : PathData, (∀ p ∈ u, p.1 ∈ x) → dotV u (mark x n) = L*dotV u id := by
    intro u hu
    induction u with
    | nil => simp [dotV]
    | cons p u ih =>
      have h1 := h p.1 (hu p (List.mem_cons_self ..))
      have h2 := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
      simp only [dotV,List.map_cons,List.sum_cons,mark,id] at h2 ⊢
      rw [h1,h2]
      ring
  rw [e w (fun p hp => hw ▸ List.mem_map_of_mem hp),ht,mul_zero] at v
  exact v

/-- Unit critical lists with three values satisfy `Crit`, with `L = 2k h_{2k}(x)`. -/
theorem critical {x : List ℝ} {i : ℕ} {a b c : ℝ} {A B C : ℕ} (hx : blocks x a b c A B C)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (ab : a < b) (bc : b < c)
    (unit : (A:ℝ)*a^2+B*b^2+C*c^2 = 1) (stat : Stationary x (2*i+5)) :
    Crit x i a b c ((2*i+6)*hom x (2*i+6)) A B C := by
  have h := forced hx ha hb hc unit stat
  have e : (((2*i+5:ℕ):ℝ)+1)*hom x (2*i+5+1) = (2*i+6)*hom x (2*i+6) := by push_cast; ring
  rw [e] at h
  exact ⟨hx,ha,hb,hc,ab,bc,sub_eq_zero.mpr (h a (Or.inl rfl)),
    sub_eq_zero.mpr (h b (Or.inr (Or.inl rfl))),sub_eq_zero.mpr (h c (Or.inr (Or.inr rfl)))⟩

/-! ## 10. The determinant factor -/

/-- Middle value occurring once: Eriksson's determinant factor is at least `k/(2(k-1))`,
with equality only for the three-entry symmetric point. Here `2k = 2i+6`. -/
theorem Crit.factor {x : List ℝ} {i : ℕ} {a b c L : ℝ} {A C : ℕ} (k : Crit x i a b c L A 1 C) :
    let F := 1 + A/(A+1)*(L/delta x (2*i+2) L a) + 1/2*(L/delta x (2*i+2) L b) +
      C/(C+1)*(L/delta x (2*i+2) L c)
    ((i:ℝ)+3)/(2*(i+2)) ≤ F ∧ (F = ((i:ℝ)+3)/(2*(i+2)) ↔ b = 0 ∧ A = 1 ∧ C = 1) := by
  intro F
  obtain ⟨low,eq⟩ := k.sharp (Or.inr (by omega))
  obtain ⟨pa,_,pc⟩ := k.signs
  have hl := k.multiplier
  have qa := div_pos hl pa
  have qc := div_pos hl pc
  have ha : (1:ℝ) ≤ A := by exact_mod_cast k.hA
  have hc : (1:ℝ) ≤ C := by exact_mod_cast k.hC
  have hi : (i:ℝ)+2 ≠ 0 := by positivity
  have e : F - ((i:ℝ)+3)/(2*(i+2)) =
      (L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) - -((i:ℝ)+1)/(i+2))/2
      + (A-1)/(2*(A+1))*(L/delta x (2*i+2) L a) + (C-1)/(2*(C+1))*(L/delta x (2*i+2) L c) := by
    have h1 : (A:ℝ)+1 ≠ 0 := by positivity
    have h2 : (C:ℝ)+1 ≠ 0 := by positivity
    unfold F
    rw [show L*(1/delta x (2*i+2) L a+1/delta x (2*i+2) L b+1/delta x (2*i+2) L c) =
      L/delta x (2*i+2) L a+L/delta x (2*i+2) L b+L/delta x (2*i+2) L c by ring]
    generalize L/delta x (2*i+2) L a = u
    generalize L/delta x (2*i+2) L b = v
    generalize L/delta x (2*i+2) L c = w
    field_simp
    ring
  have ta : 0 ≤ ((A:ℝ)-1)/(2*(A+1))*(L/delta x (2*i+2) L a) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr ha) (by positivity)) qa.le
  have tc : 0 ≤ ((C:ℝ)-1)/(2*(C+1))*(L/delta x (2*i+2) L c) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hc) (by positivity)) qc.le
  refine ⟨by linarith only [e,ta,tc,low],fun h => ?_,fun h => ?_⟩
  · rw [h,sub_self] at e
    have z {n : ℕ} {q : ℝ} (hq : 0 < q) (h : ((n:ℝ)-1)/(2*(n+1))*q = 0) : n = 1 := by
      have h1 := (mul_eq_zero.mp h).resolve_right hq.ne'
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (by positivity)
      exact_mod_cast sub_eq_zero.mp h2
    exact ⟨eq.mp (by linarith only [e,ta,tc,low]),z qa (by linarith only [e,ta,tc,low]),
      z qc (by linarith only [e,ta,tc,low])⟩
  · obtain ⟨hb,rfl,rfl⟩ := h
    rw [eq.mpr hb] at e
    apply sub_eq_zero.mp
    rw [e]
    norm_num

/-! ## 11. The second derivative along a line -/

/-- `v^T (∇² h_{n+2}) v` at `base w`, for the velocity `v` given by the second components. -/
def second (w : PathData) (n : ℕ) : ℝ :=
  (w.map (fun p => p.2*(p.2*hom (p.1::p.1::base w) n + dotV w (mark (p.1::base w) n)))).sum

def shift (w : PathData) (t : ℝ) : PathData := w.map (fun p => (p.1+t*p.2,p.2))

theorem shiftLine (w : PathData) (t s : ℝ) : line (shift w t) s = line w (t+s) := by
  unfold line shift
  rw [List.map_map]
  congr 1
  funext p
  simp only [Function.comp]
  ring

theorem velocityAt (w : PathData) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => hom (line w s) (n+1))
      ((w.map (fun p => p.2*hom (line (p::w) t) n)).sum) t := by
  have h := velocity (shift w t) n
  have e : dotV (shift w t) (mark (base (shift w t)) n) =
      (w.map (fun p => p.2*hom (line (p::w) t) n)).sum := by
    unfold dotV
    rw [shift,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    have b : base (shift w t) = line w t := by
      unfold base shift line
      rw [List.map_map]
      rfl
    change p.2*hom ((p.1+t*p.2)::base (shift w t)) n = _
    rw [b]
    rfl
  rw [e] at h
  have f : (fun s => hom (line w s) (n+1)) = fun s => hom (line (shift w t) (s-t)) (n+1) := by
    funext s
    rw [shiftLine]
    congr 2
    ring
  rw [f]
  have h' : HasDerivAt (fun s => hom (line (shift w t) s) (n+1))
      ((w.map (fun p => p.2*hom (line (p::w) t) n)).sum) (t-t) := by rwa [sub_self]
  exact h'.comp_sub_const t t

theorem sumDeriv (u w : PathData) (n : ℕ) :
    HasDerivAt (fun t => (u.map (fun p => p.2*hom (line (p::w) t) (n+1))).sum)
      ((u.map (fun p => p.2*(p.2*hom (p.1::p.1::base w) n + dotV w (mark (p.1::base w) n)))).sum) 0 := by
  induction u with
  | nil => exact hasDerivAt_const _ _
  | cons p u ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((velocity (p::w) n).const_mul p.2).add ih

/-- The second derivative of `t ↦ h_{n+2}(x + t v)` at `0`. -/
theorem secondDeriv (w : PathData) (n : ℕ) :
    deriv (deriv (fun t => hom (line w t) (n+2))) 0 = second w n := by
  have e : deriv (fun t => hom (line w t) (n+2)) =
      fun t => (w.map (fun p => p.2*hom (line (p::w) t) (n+1))).sum := by
    funext t
    exact (velocityAt w (n+1) t).deriv
  rw [e]
  exact (sumDeriv w w n).deriv

/-! ## 12. The explicit test vector fails at multiplicities `(1,1,7)`, degree six -/

theorem tallyOf (a b c : ℝ) : blocks [a,b,c,c,c,c,c,c,c] a b c (1:ℕ) (1:ℕ) (7:ℕ) := by
  intro f
  simp only [tally]
  push_cast
  ring

theorem seven : hom [1,1,1,1,1,1,1] 1 = 7 ∧ hom [1,1,1,1,1,1,1] 2 = 28 ∧
    hom [1,1,1,1,1,1,1] 3 = 84 ∧ hom [1,1,1,1,1,1,1] 4 = 210 ∧ hom [1,1,1,1,1,1,1] 5 = 462 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num [hom,horner]

/-- Conditions on the enlarged list that give the three root equations. -/
theorem rootsOf (x : List ℝ) (a b c : ℝ) (h3 : hom (c::b::a::x) 3 = 0)
    (h5 : hom (c::b::a::x) 5 = (a+b+c)*hom (c::b::a::x) 4) (z : ℝ) (hz : z = a ∨ z = b ∨ z = c) :
    hom (z::x) 5 = hom (c::b::a::x) 4*z := by
  have p1 := peel x a z 4
  have p2 := peel (a::x) b z 3
  have p3 := peel (b::a::x) c z 2
  have r1 (n : ℕ) : hom (c::b::a::x) (n+1) = c*hom (c::b::a::x) n + hom (b::a::x) (n+1) := rfl
  have r2 (n : ℕ) : hom (b::a::x) (n+1) = b*hom (b::a::x) n + hom (a::x) (n+1) := rfl
  have f : (z-a)*(z-b)*(z-c) = 0 := by rcases hz with rfl|rfl|rfl <;> ring
  have q4 := r1 3
  have q5 := r1 4
  have s5 := r2 4
  norm_num only at p1 p2 p3 q4 q5 s5
  change horner (hom x) 5 z = _
  generalize horner (hom (c::b::a::x)) 2 z = Q at *
  linear_combination p1 + (z-a)*p2 + (z-a)*(z-b)*p3 + Q*f - s5 - q5 - (z-a-b)*q4
    + ((z-a)*(z-b)-c*(z-a-b))*h3 + h5

/-- The reduced critical point: `c = 1`, `S = a + b`, `(3S+8) a b = 2(S³+6S²+18S+30)`. -/
theorem point : ∃ a b : ℝ, -(4048/1000:ℝ) < a ∧ a < -(4046/1000) ∧ 979/1000 < b ∧ b < 98/100 ∧
    hom [1,b,a,a,b,1,1,1,1,1,1,1] 3 = 0 ∧
    hom [1,b,a,a,b,1,1,1,1,1,1,1] 5 = (a+b+1)*hom [1,b,a,a,b,1,1,1,1,1,1,1] 4 := by
  let φ : ℝ → ℝ := fun S => 3*S^7+41*S^6+236*S^5+612*S^4-442*S^3-9102*S^2-26352*S-24528
  have cont : Continuous φ := by
    unfold φ
    exact ((((((((continuous_const.mul (continuous_pow 7)).add (continuous_const.mul (continuous_pow 6))).add
      (continuous_const.mul (continuous_pow 5))).add (continuous_const.mul (continuous_pow 4))).sub
      (continuous_const.mul (continuous_pow 3))).sub (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul continuous_id)).sub continuous_const)
  obtain ⟨S,⟨lo,hi⟩,root⟩ := intermediate_value_Icc
    (show (-(306728/100000):ℝ) ≤ -(306727/100000) by norm_num) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (φ (-(306728/100000))) (φ (-(306727/100000))) by
      unfold φ; constructor <;> norm_num)
  have root' : 3*S^7+41*S^6+236*S^5+612*S^4-442*S^3-9102*S^2-26352*S-24528 = 0 := root
  have neg : 3*S+8 < 0 := by linarith only [hi]
  let p := 2*(S^3+6*S^2+18*S+30)/(3*S+8)
  have hp : (3*S+8)*p = 2*(S^3+6*S^2+18*S+30) := by
    have := neg.ne
    unfold p
    field_simp
  obtain ⟨e,he⟩ : ∃ e, e = -(306727/100000)-S := ⟨_,rfl⟩
  have es : S = -(306727/100000)-e := by linarith only [he]
  have e0 : 0 ≤ e := by linarith only [he,hi]
  have e1 : e ≤ 1/100000 := by linarith only [he,lo]
  have e2 := mul_nonneg e0 (sub_nonneg.mpr e1)
  have e3 := mul_nonneg (mul_nonneg e0 e0) (sub_nonneg.mpr e1)
  have e4 := mul_nonneg e0 e0
  have e5 := mul_nonneg e4 e0
  have pl : -(3963/1000:ℝ) < p := by
    unfold p
    rw [lt_div_iff_of_neg neg,es]
    linarith only [e0,e1,e2,e3,e4,e5]
  have pu : p < -(39615/10000:ℝ) := by
    unfold p
    rw [div_lt_iff_of_neg neg,es]
    linarith only [e0,e1,e2,e3,e4,e5]
  let d := Real.sqrt (S^2-4*p)
  have dsq : d^2 = S^2-4*p := Real.sq_sqrt (by linarith only [pu,sq_nonneg S])
  have dl : 1958/1000-S < d := Real.lt_sqrt_of_sq_lt (by linarith only [lo,pu])
  have du : d < 196/100-S := (Real.sqrt_lt' (by linarith only [hi])).mpr (by linarith only [hi,pl])
  refine ⟨(S-d)/2,(S+d)/2,by linarith only [lo,du],by linarith only [hi,dl],by linarith only [dl],
    by linarith only [du],?_⟩
  obtain ⟨a,ha⟩ : ∃ a, a = (S-d)/2 := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = (S+d)/2 := ⟨_,rfl⟩
  have sum : a+b = S := by rw [ha,hb]; ring
  have prod : a*b = p := by rw [ha,hb]; linear_combination (-1/4)*dsq
  rw [← ha,← hb]
  rw [← sum,← prod] at hp
  rw [← sum] at root' neg
  obtain ⟨w1,w2,w3,w4,w5⟩ := seven
  have w0 := start [1,1,1,1,1,1,1]
  generalize [(1:ℝ),1,1,1,1,1,1] = w at *
  have third : hom (1::b::a::a::b::w) 3 =
      2*(2*((a+b)^3+6*(a+b)^2+18*(a+b)+30)-(3*(a+b)+8)*(a*b)) := by
    norm_num only [hom,horner]
    rw [w0,w1,w2,w3]
    ring
  have last : hom (1::b::a::a::b::w) 5 - (a+b+1)*hom (1::b::a::a::b::w) 4 =
      (a+b)^5+3*(a+b)^4-8*(a+b)^3*(a*b)+4*(a+b)^3-36*(a+b)^2*(a*b)+12*(a+b)^2+9*(a+b)*(a*b)^2
        -96*(a+b)*(a*b)+90*(a+b)+21*(a*b)^2-168*(a*b)+462 := by
    norm_num only [hom,horner]
    rw [w0,w1,w2,w3,w4,w5]
    ring
  refine ⟨by rw [third]; linear_combination (-2)*hp,sub_eq_zero.mp ?_⟩
  rw [last]
  apply (mul_eq_zero.mp (?_ : (3*(a+b)+8)^2*_ = 0)).resolve_left (pow_ne_zero 2 neg.ne)
  generalize a+b = s at *
  generalize a*b = q at *
  linear_combination (-1)*root' - (6*s^4+22*s^3-24*s+q*(-27*s^2-135*s-168)+84)*hp

theorem distinctValue {x : List ℝ} {L z t : ℝ} (neq : t ≠ z) (rz : poly x 2 L z = 0)
    (rt : poly x 2 L t = 0) : hom (t::z::x) 4 = L := by
  have pz : hom (z::x) 5 - L*z = 0 := rz
  unfold poly at rt
  rw [peel x z t 4] at rt
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (t-z)*(horner (hom (z::x)) 4 t-L) = 0 by
      linear_combination rt - pz)).resolve_left (sub_ne_zero.mpr neq))

theorem sameValue (x : List ℝ) (L z : ℝ) : hom (z::z::x) 4 = delta x 2 L z + L := by
  unfold delta
  rw [repeated x z 4,sub_add_cancel]
  rfl

/-- One entry `a`, one entry `b`, seven entries `c`, with velocities `α, β, γ`. -/
def path (a b c α β γ : ℝ) : PathData :=
  [(a,α),(b,β),(c,γ),(c,γ),(c,γ),(c,γ),(c,γ),(c,γ),(c,γ)]

/-- Eriksson's block form of the Hessian, at multiplicities `(1,1,7)`. -/
theorem secondBlocks {a b c L : ℝ} (k : Crit [a,b,c,c,c,c,c,c,c] 0 a b c L 1 1 7) (α β γ : ℝ) :
    second (path a b c α β γ) 4 - L*(α^2+β^2+7*γ^2) =
      L*(α+β+7*γ)^2 + 2*delta [a,b,c,c,c,c,c,c,c] 2 L a*α^2 + 2*delta [a,b,c,c,c,c,c,c,c] 2 L b*β^2 +
        56*delta [a,b,c,c,c,c,c,c,c] 2 L c*γ^2 := by
  have hx : base (path a b c α β γ) = [a,b,c,c,c,c,c,c,c] := rfl
  have ab := k.ab
  have bc := k.bc
  have ac := ab.trans bc
  have aa := sameValue [a,b,c,c,c,c,c,c,c] L a
  have bb := sameValue [a,b,c,c,c,c,c,c,c] L b
  have cc := sameValue [a,b,c,c,c,c,c,c,c] L c
  have h1 := distinctValue ab.ne k.rb k.ra
  have h2 := distinctValue ab.ne' k.ra k.rb
  have h3 := distinctValue ac.ne k.rc k.ra
  have h4 := distinctValue ac.ne' k.ra k.rc
  have h5 := distinctValue bc.ne k.rc k.rb
  have h6 := distinctValue bc.ne' k.rb k.rc
  unfold second
  rw [hx]
  generalize [a,b,c,c,c,c,c,c,c] = x at *
  simp only [path,dotV,mark,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,aa,bb,cc,h1,h2,h3,h4,h5,h6]
  ring

theorem homScale (r : ℝ) (x : List ℝ) (n : ℕ) : hom (x.map (fun z => r*z)) n = r^n*hom x n := by
  induction x generalizing n with
  | nil => cases n <;> simp [hom]
  | cons z x ih =>
    change horner (hom (x.map (fun z => r*z))) n (r*z) = r^n*horner (hom x) n z
    induction n with
    | zero => exact ih 0
    | succ n hn => rw [horner,horner,hn,ih,pow_succ]; ring

/-- The test vector `v = (1,-12,1,…,1)`, that is `1 - (n+2k-2) e₀` for `n = 9`, `2k = 6`, has
`vᵀ(∇²h₆ - λ)v > 0` at some critical point of type `(1,1,7)` on the unit sphere. The same holds
for its component `v - ⟨v,x⟩x` tangent to the sphere. -/
theorem vectorFails : ∃ a b c : ℝ, a < b ∧ b < c ∧ a^2+b^2+7*c^2 = 1 ∧
    Stationary [a,b,c,c,c,c,c,c,c] 5 ∧
    let L := 6*hom [a,b,c,c,c,c,c,c,c] 6
    let τ := a-12*b+7*c
    0 < second (path a b c 1 (-12) 1) 4 - L*152 ∧
    0 < second (path a b c (1-τ*a) (-12-τ*b) (1-τ*c)) 4 -
      L*((1-τ*a)^2+(-12-τ*b)^2+7*(1-τ*c)^2) := by
  obtain ⟨u,v,ul,uu,vl,vu,h3,h5⟩ := point
  have pos : 0 < u^2+v^2+7 := by positivity
  let r := (Real.sqrt (u^2+v^2+7))⁻¹
  have rp : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have rs : r^2*(u^2+v^2+7) = 1 := by
    unfold r
    rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have roots := rootsOf [u,v,1,1,1,1,1,1,1] u v 1 h3 h5
  let x := [r*u,r*v,r*1,r*1,r*1,r*1,r*1,r*1,r*1]
  have stat : Stationary x 5 := by
    refine ofRoots (L := r^4*hom [1,v,u,u,v,1,1,1,1,1,1,1] 4) (fun z hz => ?_)
    have two (t : ℝ) (ht : t = u ∨ t = v ∨ t = 1) :
        hom ((r*t)::x) 5 = r^4*hom [1,v,u,u,v,1,1,1,1,1,1,1] 4*(r*t) := by
      have h := homScale r (t::[u,v,1,1,1,1,1,1,1]) 5
      rw [roots t ht] at h
      change hom ((r*t)::x) 5 = _ at h
      rw [h]
      ring
    simp only [x,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact two u (Or.inl rfl)
    · exact two v (Or.inr (Or.inl rfl))
    all_goals exact two 1 (Or.inr (Or.inr rfl))
  have ab : r*u < r*v := mul_lt_mul_of_pos_left (by linarith only [uu,vl]) rp
  have bc : r*v < r*1 := mul_lt_mul_of_pos_left (by linarith only [vu]) rp
  have unit : (r*u)^2+(r*v)^2+7*(r*1)^2 = 1 := by linear_combination rs
  have k := critical (i := 0) (tallyOf (r*u) (r*v) (r*1)) le_rfl le_rfl (by norm_num) ab bc
    (by push_cast; linear_combination unit) stat
  have el : (2*((0:ℕ):ℝ)+6)*hom x (2*0+6) = 6*hom x 6 := by norm_num
  rw [el] at k
  refine ⟨r*u,r*v,r*1,ab,bc,unit,stat,?_⟩
  intro L τ
  have hl : 0 < L := k.multiplier
  obtain ⟨la,lb,lc⟩ := k.slopeLaw
  have s1 := secondBlocks k 1 (-12) 1
  have s2 := secondBlocks k (1-τ*(r*u)) (-12-τ*(r*v)) (1-τ*(r*1))
  change (_+1)*_*delta x 2 L (r*u) = L*_ at la
  change (_+1)*_*delta x 2 L (r*v) = L*_ at lb
  change (_+1)*_*delta x 2 L (r*1) = L*_ at lc
  change _ - L*_ = L*_ + 2*delta x 2 L (r*u)*_ + 2*delta x 2 L (r*v)*_ + 56*delta x 2 L (r*1)*_ at s1
  change _ - L*_ = L*_ + 2*delta x 2 L (r*u)*_ + 2*delta x 2 L (r*v)*_ + 56*delta x 2 L (r*1)*_ at s2
  obtain ⟨pa,_,pc⟩ := k.signs
  change 0 < delta x 2 L (r*u) at pa
  change 0 < delta x 2 L (r*1) at pc
  generalize delta x 2 L (r*u) = da at *
  generalize delta x 2 L (r*v) = db at *
  generalize delta x 2 L (r*1) = dc at *
  have ht : τ = r*(u-12*v+7) := by unfold τ; ring
  clear_value τ L
  unfold mean at la lb lc
  push_cast at la lb lc
  have la' : 2*u*da = L*(4*u-(u+v+7)) := mul_left_cancel₀ rp.ne' (by linear_combination la)
  have lb' : 2*v*db = L*(4*v-(u+v+7)) := mul_left_cancel₀ rp.ne' (by linear_combination lb)
  have ga : 2*L ≤ da := by
    by_contra! bad
    have h1 := mul_pos (show 0 < -u by linarith only [uu]) (sub_pos.mpr bad)
    have h2 := mul_pos hl (show 0 < u+v+7 by linarith only [ul,vl])
    linarith only [h1,h2,la']
  have gb : -(9/1000)*L ≤ db := by
    by_contra! bad
    have h1 := mul_pos (show 0 < v by linarith only [vl]) (sub_pos.mpr bad)
    have h2 := mul_pos hl (show 0 < 4*v-(u+v+7)+(18/1000)*v by linarith only [uu,vl])
    linarith only [h1,h2,lb']
  have main : 17*L < L*16+2*da+288*db+56*dc := by linarith only [hl,ga,gb,pc]
  have e1 : second (path (r*u) (r*v) (r*1) 1 (-12) 1) 4 - L*152 = L*16+2*da+288*db+56*dc := by
    linear_combination s1
  refine ⟨by rw [e1]; linarith only [main,hl],?_⟩
  have small : 4*τ^2 < 17 := by
    have h1 : 0 < 17*(u^2+v^2+7) - 4*(u-12*v+7)^2 := by nlinarith only [ul,uu,vl,vu]
    have h2 := mul_pos (pow_pos rp 2) h1
    rw [ht]
    linarith only [h2,rs]
  rw [s2]
  have e2 : L*(1-τ*(r*u)+(-12-τ*(r*v))+7*(1-τ*(r*1)))^2+2*da*(1-τ*(r*u))^2+2*db*(-12-τ*(r*v))^2+
      56*dc*(1-τ*(r*1))^2 = (L*16+2*da+288*db+56*dc) - 4*L*τ^2 := by
    have hτ : τ = r*u-12*(r*v)+7*(r*1) := by rw [ht]; ring
    linear_combination (-2*τ+τ^2*(r*u))*la + (24*τ+τ^2*(r*v))*lb + 7*(-2*τ+τ^2*(r*1))*lc
      + 4*L*τ^2*unit + 8*L*τ*hτ
  rw [e2]
  linarith only [main,mul_pos hl (sub_pos.mpr small)]

/-! ## 13. A tangent direction in which `h_{2k}` decreases, in every degree -/

theorem distinctAny {x : List ℝ} {m : ℕ} {L z t : ℝ} (neq : t ≠ z) (rz : poly x m L z = 0)
    (rt : poly x m L t = 0) : hom (t::z::x) (m+2) = L := by
  have pz : hom (z::x) (m+3) - L*z = 0 := rz
  unfold poly at rt
  rw [peel x z t (m+2)] at rt
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (t-z)*(horner (hom (z::x)) (m+2) t-L) = 0 by
      linear_combination rt - pz)).resolve_left (sub_ne_zero.mpr neq))

theorem sameAny (x : List ℝ) (m : ℕ) (L z : ℝ) : hom (z::z::x) (m+2) = delta x m L z + L := by
  unfold delta
  rw [repeated x z (m+2),sub_add_cancel]
  rfl

/-- The list `x` with the velocity `v z` at every entry `z`. -/
def spread (x : List ℝ) (v : ℝ → ℝ) : PathData := x.map (fun z => (z,v z))

theorem spreadBase (x : List ℝ) (v : ℝ → ℝ) : base (spread x v) = x := by
  simp [spread,base,Function.comp_def]

theorem spreadSum (x : List ℝ) (v : ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    ((spread x v).map g).sum = tally (fun z => g (z,v z)) x := by
  unfold spread
  induction x with
  | nil => rfl
  | cons z x ih => simp only [List.map_cons,List.sum_cons,tally,ih]

namespace Crit
variable {x : List ℝ} {i : ℕ} {a b c L : ℝ} {A B C : ℕ}

/-- Eriksson's block form of the Hessian, on vectors that are constant on blocks. -/
theorem blockForm (k : Crit x i a b c L A B C) (v : ℝ → ℝ) :
    second (spread x v) (2*i+4) - L*(A*v a^2+B*v b^2+C*v c^2) =
      L*(A*v a+B*v b+C*v c)^2 + A*(A+1)*delta x (2*i+2) L a*v a^2 +
        B*(B+1)*delta x (2*i+2) L b*v b^2 + C*(C+1)*delta x (2*i+2) L c*v c^2 := by
  have ab := k.ab
  have bc := k.bc
  have ac := ab.trans bc
  have aa : hom (a::a::x) (2*i+4) = _ := sameAny x (2*i+2) L a
  have bb : hom (b::b::x) (2*i+4) = _ := sameAny x (2*i+2) L b
  have cc : hom (c::c::x) (2*i+4) = _ := sameAny x (2*i+2) L c
  have h1 : hom (a::b::x) (2*i+4) = L := distinctAny ab.ne k.rb k.ra
  have h2 : hom (b::a::x) (2*i+4) = L := distinctAny ab.ne' k.ra k.rb
  have h3 : hom (a::c::x) (2*i+4) = L := distinctAny ac.ne k.rc k.ra
  have h4 : hom (c::a::x) (2*i+4) = L := distinctAny ac.ne' k.ra k.rc
  have h5 : hom (b::c::x) (2*i+4) = L := distinctAny bc.ne k.rc k.rb
  have h6 : hom (c::b::x) (2*i+4) = L := distinctAny bc.ne' k.rb k.rc
  have inner (z : ℝ) : dotV (spread x v) (mark (z::x) (2*i+4)) =
      A*(v a*hom (a::z::x) (2*i+4))+B*(v b*hom (b::z::x) (2*i+4))+C*(v c*hom (c::z::x) (2*i+4)) := by
    unfold spread
    rw [probe,k.freq]
    rfl
  unfold second
  rw [spreadSum,k.freq]
  simp only [spreadBase,inner,aa,bb,cc,h1,h2,h3,h4,h5,h6]
  ring

/-- Subtracting the component along `x` lowers the form by `(2k-2) L ⟨v,x⟩²`. -/
theorem project (k : Crit x i a b c L A B C) (unit : (A:ℝ)*a^2+B*b^2+C*c^2 = 1) (v : ℝ → ℝ)
    {τ : ℝ} (hτ : A*a*v a+B*b*v b+C*c*v c = τ) :
    L*(A*(v a-τ*a)+B*(v b-τ*b)+C*(v c-τ*c))^2 + A*(A+1)*delta x (2*i+2) L a*(v a-τ*a)^2 +
        B*(B+1)*delta x (2*i+2) L b*(v b-τ*b)^2 + C*(C+1)*delta x (2*i+2) L c*(v c-τ*c)^2 =
      L*(A*v a+B*v b+C*v c)^2 + A*(A+1)*delta x (2*i+2) L a*v a^2 +
        B*(B+1)*delta x (2*i+2) L b*v b^2 + C*(C+1)*delta x (2*i+2) L c*v c^2 -
        (2*i+4)*L*τ^2 := by
  obtain ⟨la,lb,lc⟩ := k.slopeLaw
  unfold mean at la lb lc
  linear_combination (A*(-2*τ*v a+τ^2*a))*la + (B*(-2*τ*v b+τ^2*b))*lb + (C*(-2*τ*v c+τ^2*c))*lc
    + (2*i+4)*L*τ^2*unit - 2*(2*i+4)*L*τ*hτ

/-- Middle value occurring once, any degree `2k ≥ 6`: there is a tangent vector, constant on blocks,
at which the second derivative of `h_{2k}` along the sphere is negative. -/
theorem saddle (k : Crit x i a b c L A 1 C) (unit : (A:ℝ)*a^2+(1:ℕ)*b^2+C*c^2 = 1) :
    ∃ v : ℝ → ℝ, A*a*v a+(1:ℕ)*b*v b+C*c*v c = 0 ∧
      second (spread x v) (2*i+4) - L*(A*v a^2+(1:ℕ)*v b^2+C*v c^2) < 0 := by
  obtain ⟨pa,pb,pc⟩ := k.signs
  have hl := k.multiplier
  have low := k.factor.1
  have ab := k.ab
  have bc := k.bc
  have ac := ab.trans bc
  let μ := 1 + A*L/((A+1)*delta x (2*i+2) L a) + C*L/((C+1)*delta x (2*i+2) L c)
  have mp : 0 < μ := by unfold μ; positivity
  let u : ℝ → ℝ := fun z => if z = a then -(L/((A+1)*delta x (2*i+2) L a)) else
    if z = b then μ else -(L/((C+1)*delta x (2*i+2) L c))
  have ua : u a = -(L/((A+1)*delta x (2*i+2) L a)) := by simp [u]
  have ub : u b = μ := by simp [u,ab.ne']
  have uc : u c = -(L/((C+1)*delta x (2*i+2) L c)) := by simp [u,ac.ne',bc.ne']
  let τ := A*a*u a+(1:ℕ)*b*u b+C*c*u c
  refine ⟨fun z => u z - τ*z,?_,?_⟩
  · have h : τ = A*a*u a+(1:ℕ)*b*u b+C*c*u c := rfl
    clear_value τ
    linear_combination -h - τ*unit
  · have hτ : A*a*u a+(1:ℕ)*b*u b+C*c*u c = τ := rfl
    clear_value τ
    rw [k.blockForm,k.project unit u hτ]
    have F : 0 < 1 + A/(A+1)*(L/delta x (2*i+2) L a) + 1/2*(L/delta x (2*i+2) L b) +
        C/(C+1)*(L/delta x (2*i+2) L c) := lt_of_lt_of_le (by positivity) low
    have main : L*(A*u a+(1:ℕ)*u b+C*u c)^2 + A*(A+1)*delta x (2*i+2) L a*u a^2 +
        (1:ℕ)*((1:ℕ)+1)*delta x (2*i+2) L b*u b^2 + C*(C+1)*delta x (2*i+2) L c*u c^2 =
        2*delta x (2*i+2) L b*μ*(1 + A/(A+1)*(L/delta x (2*i+2) L a) +
          1/2*(L/delta x (2*i+2) L b) + C/(C+1)*(L/delta x (2*i+2) L c)) := by
      rw [ua,ub,uc]
      unfold μ
      have h1 := pa.ne'
      have h2 := pb.ne
      have h3 := pc.ne'
      have h4 : (A:ℝ)+1 ≠ 0 := by positivity
      have h5 : (C:ℝ)+1 ≠ 0 := by positivity
      generalize delta x (2*i+2) L a = da at *
      generalize delta x (2*i+2) L b = db at *
      generalize delta x (2*i+2) L c = dc at *
      push_cast
      field_simp
      ring
    rw [main]
    have h1 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos pb) mp) F
    have h2 : 0 ≤ (2*i+4)*L*τ^2 := by positivity
    linarith only [h1,h2]

end Crit

end
end OAMD.Hunter
