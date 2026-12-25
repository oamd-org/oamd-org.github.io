import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Which multiplicities occur at three-level critical points in degree six

`hom x n` is the complete homogeneous symmetric polynomial of degree `n` evaluated at the
entries of the list `x`. The main results are `classification` and `levels`.
Sections 1 to 6 are taken from the study OAMD-2026-0005, with small changes.
-/

/-! ## 1. Complete homogeneous polynomials of a list -/

namespace OAMD.Levels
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

/-- `poly x 2 L t = h₅(t, x) - L t`. Its zeros are the values allowed at a critical point. -/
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

variable {xs : List ℝ} {m : ℕ} {a b c L A C : ℝ}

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

/-- The list has `A` entries `a`, one entry `b` and `C` entries `c`, expressed by sums of all functions. -/
def blocks (xs : List ℝ) (a b c A C : ℝ) :=
  ∀ f : ℝ → ℝ, tally f xs = A*f a + f b + C*f c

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

/-! ## 4. A zero value forces symmetry -/

/-- If one node is zero then the configuration is symmetric. -/
theorem zeroRigidity {x : List ℝ} {a b c A C L : ℝ}
    (f : blocks x a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C)
    (ab : a < b) (bc : b < c) (hl : 0 < L)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0)
    (zero : a*b*c = 0) : b = 0 ∧ a+c = 0 ∧ A = C := by
  have r0 : poly x 2 L 0 = 0 := by
    rcases mul_eq_zero.mp zero with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact h ▸ ra
      · exact h ▸ rb
    · exact h ▸ rc
  have h5 : hom x 5 = 0 := by
    change 0 * horner (hom x) 4 0 + hom x 5 - L * 0 = 0 at r0
    simpa using r0
  have marked (t : ℝ) (rt : poly x 2 L t = 0) : term x 4 t = L*t := by
    change term x 4 t + hom x 5 - L*t = 0 at rt
    rw [h5,add_zero] at rt
    exact sub_eq_zero.mp rt
  have sums (n : ℕ) := eulerSum x n
  have e := sums 4
  rw [f,marked a ra,marked b rb,marked c rc] at e
  norm_num [h5] at e
  have mean : A*a+b+C*c = 0 :=
    (mul_eq_zero.mp (show L*(A*a+b+C*c) = 0 by linarith only [e])).resolve_left hl.ne'
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  have mid : b = 0 := by
    rcases mul_eq_zero.mp zero with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rw [h] at mean
        linarith only [mean,show 0 < b by linarith,mul_pos cp (show 0 < c by linarith)]
      · exact h
    · rw [h] at mean
      linarith only [mean,show b < 0 by linarith,mul_neg_of_pos_of_neg ap (show a < 0 by linarith)]
  subst b
  have one : hom x 0 = 1 := by
    have base (y : List ℝ) : hom y 0 = 1 := by
      induction y with
      | nil => rfl
      | cons _ _ ih => exact ih
    exact base x
  have e0 := sums 0
  have e1 := sums 1
  have e2 := sums 2
  rw [f] at e0 e1 e2
  norm_num [term,horner,one] at e0 e1 e2
  have h1 : hom x 1 = 0 := by linarith only [e0,mean]
  rw [h1] at e1 e2
  have h2 : 0 < hom x 2 := by
    linarith only [e1,mul_pos ap (sq_pos_of_ne_zero ab.ne),mul_nonneg cp.le (sq_nonneg c)]
  have h3 : 3*hom x 3 = (a+c)*(2*hom x 2) := by
    linarith only [e2, congrArg (fun z => (a+c)*z) e1,
      congrArg (fun z => (hom x 2-a*c)*z) mean]
  have aug : hom (c::0::a::x) 3 = 0 := (balances ab bc ra rb rc).2.1
  norm_num [hom,horner,one,h1] at aug
  have pos : 0 < 5*hom x 2 + 3*(a^2+c^2) := by positivity
  have symm : a+c = 0 :=
    (mul_eq_zero.mp (show (a+c)*(5*hom x 2 + 3*(a^2+c^2)) = 0 by
      linarith only [aug,h3])).resolve_right pos.ne'
  refine ⟨rfl,symm,sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (show (A-C)*a = 0 by
    linarith only [mean,congrArg (fun z => C*z) symm])).resolve_right ab.ne

/-! ## 5. Critical points on the sphere and the three root equations -/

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

/-- The three root equations. -/
def Rows (x : List ℝ) (a b c L : ℝ) :=
  hom (a::x) 5 = L*a ∧ hom (b::x) 5 = L*b ∧ hom (c::x) 5 = L*c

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

theorem start (x : List ℝ) : hom x 0 = 1 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The derivative of `h_{n+1}` along a line with an arbitrary velocity at every entry. -/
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

/-- `x` is a critical point of `h₆` on its sphere: every tangent direction has zero derivative. -/
def Stationary (x : List ℝ) : Prop :=
  ∀ w : PathData, base w = x → dotV w id = 0 →
    HasDerivAt (fun t => hom (line w t) 6) 0 0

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

theorem ofRows {x : List ℝ} {a b c A C L : ℝ} (hx : blocks x a b c A C)
    (r : Rows x a b c L) : Stationary x := by
  intro w hw ht
  have h := velocity w 5
  rw [hw] at h
  have e : tally (fun z => (mark x 5 z - L*z)^2) (base w) = 0 := by
    rw [hw,hx]
    simp [mark,r.1,r.2.1,r.2.2]
  rw [dotZero w _ L e,ht,mul_zero] at h
  exact h

theorem probe (x : List ℝ) (v f : ℝ → ℝ) :
    dotV (x.map (fun z => (z,v z))) f = tally (fun z => v z * f z) x := by
  induction x with
  | nil => rfl
  | cons z x ih =>
    simp only [List.map_cons,dotV,List.sum_cons,tally] at ih ⊢
    rw [ih]

/-- At a unit critical list the root equations hold with `L = 6 h₆(x)`. -/
theorem forced {x : List ℝ} {a b c A C : ℝ} (hx : blocks x a b c A C)
    (ha : 0 < A) (hc : 0 < C) (unit : A*a^2+b^2+C*c^2 = 1) (stat : Stationary x) :
    Rows x a b c (6 * hom x 6) := by
  let L := 6 * hom x 6
  let g := mark x 5
  let v := fun z => g z - L*z
  let w := x.map (fun z => (z,v z))
  have hw : base w = x := by simp [w,base,Function.comp_def]
  have e := eulerSum x 5
  rw [hx] at e
  norm_num at e
  change A*(a*g a)+b*g b+C*(c*g c) = 6 * hom x 6 at e
  have tang : A*(v a*a)+v b*b+C*(v c*c) = 0 := by
    unfold v L
    linarith only [e,congrArg (fun z => (6 * hom x 6)*z) unit]
  have ht : dotV w id = 0 := by
    unfold w
    rw [probe,hx]
    exact tang
  have hv := velocity w 5
  rw [hw] at hv
  have hz : dotV w g = 0 := hv.unique (stat w hw ht)
  unfold w at hz
  rw [probe,hx] at hz
  have sq : A*(v a)^2 + (v b)^2 + C*(v c)^2 = 0 := by
    unfold v at hz tang ⊢
    linarith only [hz,congrArg (fun z => L*z) tang]
  have ap := mul_nonneg ha.le (sq_nonneg (v a))
  have cp := mul_nonneg hc.le (sq_nonneg (v c))
  have bp := sq_nonneg (v b)
  have ea := (mul_eq_zero.mp (show A*(v a)^2 = 0 by linarith only [sq,ap,bp,cp])).resolve_left ha.ne'
  have eb : (v b)^2 = 0 := by linarith only [sq,ap,bp,cp]
  have ec := (mul_eq_zero.mp (show C*(v c)^2 = 0 by linarith only [sq,ap,bp,cp])).resolve_left hc.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ea),sub_eq_zero.mp (sq_eq_zero_iff.mp eb),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ec)⟩

/-- Criticality on the unit sphere is equivalent to the three root equations. -/
theorem stationaryIff {x : List ℝ} {a b c A C : ℝ} (hx : blocks x a b c A C)
    (ha : 0 < A) (hc : 0 < C) (unit : A*a^2+b^2+C*c^2 = 1) :
    Stationary x ↔ Rows x a b c (6 * hom x 6) :=
  ⟨forced hx ha hc unit,ofRows hx⟩

/-! ## 6. The multiplier is positive -/

/-- The three root equations with ordered nodes already force `0 < L`. -/
theorem multiplierPos {x : List ℝ} {a b c L : ℝ} (ab : a < b) (bc : b < c)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0) : 0 < L := by
  obtain ⟨_,h3,h4⟩ := balances ab bc ra rb rc
  have spread (w : List ℝ) : 0 ≤ 2*hom w 2 - (hom w 1)^2 := by
    induction w with
    | nil => norm_num [hom]
    | cons z w h =>
      change 0 ≤ 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2
      rw [start]
      linarith [sq_nonneg z]
  have grow (z : ℝ) (w : List ℝ) :
      2*hom (z::w) 2 - (hom (z::w) 1)^2 = z^2 + (2*hom w 2 - (hom w 1)^2) := by
    change 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2 = _
    rw [start]
    ring
  have pp : 0 < a^2+b^2+c^2 := by
    by_cases hz : a = 0
    · have : 0 < b := by linarith
      positivity
    · positivity
  have q (z : ℝ) : 0 < hom (z::c::b::a::x) 2 := by
    have h := grow z (c::b::a::x)
    rw [grow c,grow b,grow a] at h
    linarith only [h,pp,spread x,sq_nonneg z,sq_nonneg (hom (z::c::b::a::x) 1)]
  have row (z : ℝ) : term (c::b::a::x) 3 z = z^2*hom (z::c::b::a::x) 2 := by
    change z*(z*hom (z::c::b::a::x) 2 + hom (c::b::a::x) 3) = _
    rw [show hom (c::b::a::x) 3 = 0 from h3]
    ring
  have rest (w : List ℝ) : 0 ≤ tally (term (c::b::a::x) 3) w := by
    induction w with
    | nil => exact le_rfl
    | cons z w h =>
      refine add_nonneg ?_ h
      rw [row]
      exact mul_nonneg (sq_nonneg z) (q z).le
  have e := eulerSum (c::b::a::x) 3
  simp only [tally] at e
  rw [row,row,row,show hom (c::b::a::x) (3+1) = L from h4] at e
  have pa := mul_nonneg (sq_nonneg a) (q a).le
  have pb := mul_nonneg (sq_nonneg b) (q b).le
  have pc := mul_nonneg (sq_nonneg c) (q c).le
  have some : 0 < c^2*hom (c::c::b::a::x) 2 + (b^2*hom (b::c::b::a::x) 2 +
      (a^2*hom (a::c::b::a::x) 2 + tally (term (c::b::a::x) 3) x)) := by
    by_cases hz : a = 0
    · have hb : 0 < b := by linarith
      have := mul_pos (sq_pos_of_ne_zero hb.ne') (q b)
      linarith only [this,pa,pc,rest x]
    · have := mul_pos (sq_pos_of_ne_zero hz) (q a)
      linarith only [this,pb,pc,rest x]
  norm_num at e
  linarith only [some,e]

/-! ## 7. The two equations for three real levels -/

/-- The power sum of the enlarged list: weights `A+1`, `2`, `C+1` at `a`, `b`, `c`. -/
def pw (A C a b c : ℝ) (k : ℕ) : ℝ := (A+1)*a^k + 2*b^k + (C+1)*c^k

/-- Newton's recursion for the complete homogeneous polynomials in terms of power sums. -/
def n2 (p : ℕ → ℝ) : ℝ := (p 1*p 1 + p 2)/2
def n3 (p : ℕ → ℝ) : ℝ := (p 1*n2 p + p 2*p 1 + p 3)/3
def n4 (p : ℕ → ℝ) : ℝ := (p 1*n3 p + p 2*n2 p + p 3*p 1 + p 4)/4
def n5 (p : ℕ → ℝ) : ℝ := (p 1*n4 p + p 2*n3 p + p 3*n2 p + p 4*p 1 + p 5)/5

/-- The two equations `H₃ = 0` and `H₅ = (a+b+c) H₄`. -/
def Solves (A C a b c : ℝ) : Prop :=
  n3 (pw A C a b c) = 0 ∧ n5 (pw A C a b c) = (a+b+c)*n4 (pw A C a b c)

theorem newton {x : List ℝ} {a b c A C : ℝ} (f : blocks x a b c A C) :
    hom (c::b::a::x) 3 = n3 (pw A C a b c) ∧
    hom (c::b::a::x) 4 = n4 (pw A C a b c) ∧
    hom (c::b::a::x) 5 = n5 (pw A C a b c) := by
  set y := c::b::a::x with hy
  have sums (n : ℕ) : (A+1)*term y n a + 2*term y n b + (C+1)*term y n c =
      ((n:ℝ)+1)*hom y (n+1) := by
    rw [← eulerSum]
    change _ = term y n c + (term y n b + (term y n a + tally (term y n) x))
    rw [f]
    ring
  have s0 := sums 0
  have s1 := sums 1
  have s2 := sums 2
  have s3 := sums 3
  have s4 := sums 4
  simp only [term,horner,start,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add,one_mul,mul_one]
    at s0 s1 s2 s3 s4
  have e1 : hom y 1 = pw A C a b c 1 := by unfold pw; linear_combination -s0
  have e2 : hom y 2 = n2 (pw A C a b c) := by
    unfold n2; rw [← e1]; unfold pw
    linear_combination (-1/2)*s1 + (1/2)*hom y 1*s0
  have e3 : hom y 3 = n3 (pw A C a b c) := by
    unfold n3; rw [← e2,← e1]; unfold pw
    linear_combination (-1/3)*s2 + (1/3)*hom y 2*s0
  have e4 : hom y 4 = n4 (pw A C a b c) := by
    unfold n4; rw [← e3,← e2,← e1]; unfold pw
    linear_combination (-1/4)*s3 + (1/4)*hom y 3*s0
  have e5 : hom y 5 = n5 (pw A C a b c) := by
    unfold n5; rw [← e4,← e3,← e2,← e1]; unfold pw
    linear_combination (-1/5)*s4 + (1/5)*hom y 4*s0
  exact ⟨e3,e4,e5⟩

/-- Solutions of the two equations satisfy the three root equations. -/
theorem rowsOfSolves {x : List ℝ} {a b c A C : ℝ} (f : blocks x a b c A C)
    (s : Solves A C a b c) : Rows x a b c (n4 (pw A C a b c)) := by
  obtain ⟨e3,e4,e5⟩ := newton f
  obtain ⟨s3,s5⟩ := s
  set L := n4 (pw A C a b c)
  rw [s3] at e3
  rw [s5] at e5
  have r5 : hom (c::b::a::x) 5 = c*hom (c::b::a::x) 4 + hom (b::a::x) 5 := rfl
  have r4 : hom (c::b::a::x) 4 = c*hom (c::b::a::x) 3 + hom (b::a::x) 4 := rfl
  have q5 : hom (b::a::x) 5 = b*hom (b::a::x) 4 + hom (a::x) 5 := rfl
  have k4 : hom (b::a::x) 4 = L := by rw [← e4,r4,e3]; ring
  have k5 : hom (a::x) 5 = L*a := by
    rw [e4,e5] at r5
    rw [k4] at q5
    linear_combination -r5 - q5
  have pb : hom (b::x) 5 = (b-a)*hom (b::a::x) 4 + hom (a::x) 5 := peel x a b 4
  have pc : hom (c::x) 5 = (c-a)*hom (c::a::x) 4 + hom (a::x) 5 := peel x a c 4
  have qc : hom (c::a::x) 4 = (c-b)*hom (c::b::a::x) 3 + hom (b::a::x) 4 := peel (a::x) b c 3
  refine ⟨k5,?_,?_⟩
  · rw [pb,k4,k5]; ring
  · rw [pc,qc,e3,k4,k5]; ring

/-- The reflection `x ↦ -x` exchanges the outer multiplicities. -/
theorem Solves.flip {A C a b c : ℝ} (s : Solves A C a b c) : Solves C A (-c) (-b) (-a) := by
  have q1 : pw C A (-c) (-b) (-a) 1 = - pw A C a b c 1 := by unfold pw; ring
  have q2 : pw C A (-c) (-b) (-a) 2 = pw A C a b c 2 := by unfold pw; ring
  have q3 : pw C A (-c) (-b) (-a) 3 = - pw A C a b c 3 := by unfold pw; ring
  have q4 : pw C A (-c) (-b) (-a) 4 = pw A C a b c 4 := by unfold pw; ring
  have q5 : pw C A (-c) (-b) (-a) 5 = - pw A C a b c 5 := by unfold pw; ring
  have m2 : n2 (pw C A (-c) (-b) (-a)) = n2 (pw A C a b c) := by unfold n2; rw [q1,q2]; ring
  have m3 : n3 (pw C A (-c) (-b) (-a)) = -n3 (pw A C a b c) := by
    unfold n3; rw [m2,q1,q2,q3]; ring
  have m4 : n4 (pw C A (-c) (-b) (-a)) = n4 (pw A C a b c) := by
    unfold n4; rw [m3,m2,q1,q2,q3,q4]; ring
  have m5 : n5 (pw C A (-c) (-b) (-a)) = -n5 (pw A C a b c) := by
    unfold n5; rw [m4,m3,m2,q1,q2,q3,q4,q5]; ring
  refine ⟨by rw [m3,s.1,neg_zero],?_⟩
  rw [m5,m4,s.2]; ring

/-! ## 8. Scaling, and unit length -/

theorem homScale (r : ℝ) (x : List ℝ) (n : ℕ) :
    hom (x.map (fun z => r*z)) n = r^n*hom x n := by
  induction x generalizing n with
  | nil => cases n <;> simp [hom]
  | cons z x ih =>
    induction n with
    | zero => rw [start,start]; ring
    | succ n prev =>
      have e1 : hom ((z::x).map (fun z => r*z)) (n+1) =
          (r*z)*hom ((z::x).map (fun z => r*z)) n + hom (x.map (fun z => r*z)) (n+1) := rfl
      have e2 : hom (z::x) (n+1) = z*hom (z::x) n + hom x (n+1) := rfl
      rw [e1,e2,prev,ih]; ring

theorem rowsScale {x : List ℝ} {a b c L : ℝ} (r : ℝ) (h : Rows x a b c L) :
    Rows (x.map (fun z => r*z)) (r*a) (r*b) (r*c) (r^4*L) := by
  have k (z : ℝ) (e : hom (z::x) 5 = L*z) :
      hom ((r*z)::x.map (fun z => r*z)) 5 = r^4*L*(r*z) := by
    have s := homScale r (z::x) 5
    rw [List.map_cons,e] at s
    rw [s]; ring
  exact ⟨k a h.1,k b h.2.1,k c h.2.2⟩

theorem tallyReplicate (g : ℝ → ℝ) (z : ℝ) (n : ℕ) (y : List ℝ) :
    tally g (List.replicate n z ++ y) = n*g z + tally g y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,tally,ih]
    push_cast; ring

/-- The sorted list with `A` entries `a`, one entry `b` and `C` entries `c`. -/
def pattern (A C : ℕ) (a b c : ℝ) : List ℝ :=
  List.replicate A a ++ b :: List.replicate C c

theorem blocksPattern (A C : ℕ) (a b c : ℝ) : blocks (pattern A C a b c) a b c A C := by
  intro g
  have e := tallyReplicate g c C []
  rw [List.append_nil] at e
  rw [pattern,tallyReplicate,tally,e,tally]
  ring

/-- Every solution of the two equations gives a critical point of unit length. -/
theorem realise {A C : ℕ} (hA : 1 ≤ A) {a b c : ℝ} (ab : a < b)
    (s : Solves A C a b c) :
    ∃ r : ℝ, 0 < r ∧ A*(r*a)^2 + (r*b)^2 + C*(r*c)^2 = 1 ∧
      Stationary (pattern A C (r*a) (r*b) (r*c)) := by
  have wa : (1:ℝ) ≤ A := by exact_mod_cast hA
  have wc : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have pos : 0 < A*a^2 + b^2 + C*c^2 := by
    have h1 := mul_nonneg wc (sq_nonneg c)
    have h2 := mul_nonneg (sub_nonneg.mpr wa) (sq_nonneg a)
    have h3 : 0 < a^2+b^2 := by
      by_cases hz : a = 0
      · have hb : 0 < b := by linarith
        positivity
      · positivity
    linarith only [h1,h2,h3]
  set S := A*a^2 + b^2 + C*c^2 with hS
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr pos
  have hq : Real.sqrt S^2 = S := Real.sq_sqrt pos.le
  have hr : (Real.sqrt S)⁻¹^2*S = 1 := by
    rw [inv_pow,hq,inv_mul_cancel₀ pos.ne']
  refine ⟨(Real.sqrt S)⁻¹,inv_pos.mpr hs,by linear_combination hr,?_⟩
  have rows := rowsScale (Real.sqrt S)⁻¹ (rowsOfSolves (blocksPattern A C a b c) s)
  have shape : (pattern A C a b c).map (fun z => (Real.sqrt S)⁻¹*z) =
      pattern A C ((Real.sqrt S)⁻¹*a) ((Real.sqrt S)⁻¹*b) ((Real.sqrt S)⁻¹*c) := by
    simp [pattern]
  rw [shape] at rows
  exact ofRows (blocksPattern A C _ _ _) rows

/-! ## 9. Existence for `A < C ≤ 4A+3`, with `c = 1` -/

/-- `6 H₃` for the levels `a, b, 1`. -/
def cub (A C b a : ℝ) : ℝ :=
  ((A+1)*a+2*b+(C+1))^3 + 3*((A+1)*a+2*b+(C+1))*((A+1)*a^2+2*b^2+(C+1)) +
    2*((A+1)*a^3+2*b^3+(C+1))

theorem cub_eq (A C a b : ℝ) : cub A C b a = 6*n3 (pw A C a b 1) := by
  unfold cub n3 n2 pw; ring

theorem cub_mono {A C b a a' : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (h : a < a') :
    cub A C b a < cub A C b a' := by
  let f : ℝ → ℝ := fun z => ((A+1)*z+2*b+(C+1)+z)^2 + z^2 + ((A+1)*z^2+2*b^2+(C+1))
  have pos (z : ℝ) : 0 < f z := by
    have : 0 < A+1 := by linarith
    have : 0 < C+1 := by linarith
    unfold f; positivity
  have e : cub A C b a' - cub A C b a = (A+1)*(a'-a)/2*(f a + 4*f ((a+a')/2) + f a') := by
    unfold cub f; ring
  have p1 := pos a
  have p2 := pos ((a+a')/2)
  have p3 := pos a'
  have p4 : 0 < (A+1)*(a'-a)/2 := by
    have : 0 < A+1 := by linarith
    have : 0 < a'-a := by linarith
    positivity
  have := mul_pos p4 (show 0 < f a + 4*f ((a+a')/2) + f a' by linarith)
  linarith only [this,e]

theorem cub_lt {A C b a a' : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (h : cub A C b a < cub A C b a') :
    a < a' := by
  by_contra! le
  rcases le.lt_or_eq with g|g
  · exact absurd (cub_mono (b:=b) hA hC g) (not_lt.mpr h.le)
  · rw [g] at h; exact lt_irrefl _ h

theorem cub_cont (A C : ℝ) : Continuous (fun p : ℝ × ℝ => cub A C p.1 p.2) := by
  unfold cub; fun_prop

theorem cub_root {A C b : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    ∃ a, a < 0 ∧ cub A C b a = 0 := by
  have right : 0 < cub A C b 0 := by
    unfold cub; norm_num; positivity
  have left : cub A C b (-(C+3)) < 0 := by
    have b3 : b^3 ≤ 1 := pow_le_one₀ h0 h1
    have hk : 0 ≤ (A-1)*(C+3) := mul_nonneg (by linarith) (by linarith)
    have hu : (A+1)*(-(C+3))+2*b+(C+1) < 0 := by linarith only [hk,hC,h1]
    have hp : 0 < (A+1)*(-(C+3))^2+2*b^2+(C+1) := by
      have : 0 < A+1 := by linarith
      positivity
    have k3 : (C+3) ≤ (C+3)^3 := by
      have : 0 ≤ (C+3)*((C+3)^2-1) := mul_nonneg (by linarith) (by nlinarith)
      linarith only [this]
    have hq : (A+1)*(-(C+3))^3+2*b^3+(C+1) < 0 := by
      have : 0 ≤ (A-1)*(C+3)^3 := mul_nonneg (by linarith) (by positivity)
      linarith only [this,k3,b3,hC]
    have t1 : ((A+1)*(-(C+3))+2*b+(C+1))^3 < 0 := Odd.pow_neg (by decide) hu
    have t2 := mul_neg_of_neg_of_pos hu hp
    unfold cub
    linarith only [t1,t2,hq]
  have cont : ContinuousOn (fun a => cub A C b a) (Set.Icc (-(C+3)) 0) := by
    unfold cub; fun_prop
  obtain ⟨a,ha,e⟩ := intermediate_value_Ioo (by linarith) cont ⟨left,right⟩
  exact ⟨a,ha.2,e⟩

/-- `H₄ > 0` once `H₃ = 0`. -/
theorem n4_pos {A C a b : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (h : n3 (pw A C a b 1) = 0) :
    0 < n4 (pw A C a b 1) := by
  have pa : 0 < A+1 := by linarith
  have pc : 0 < C+1 := by linarith
  have e : 8*n4 (pw A C a b 1) = (pw A C a b 1 2)^2 + pw A C a b 1 4 +
      ((A+1)*(a*(pw A C a b 1 1+a))^2 + 2*(b*(pw A C a b 1 1+b))^2 +
        (C+1)*(pw A C a b 1 1+1)^2) := by
    have s2 : pw A C a b 1 2 = (A+1)*a^2+2*b^2+(C+1) := by unfold pw; ring
    have s3 : pw A C a b 1 3 = (A+1)*a^3+2*b^3+(C+1) := by unfold pw; ring
    have s4 : pw A C a b 1 4 = (A+1)*a^4+2*b^4+(C+1) := by unfold pw; ring
    unfold n4 n2
    rw [h]
    generalize pw A C a b 1 1 = u
    rw [s2,s3,s4]
    ring
  have h2 : 0 < pw A C a b 1 2 := by unfold pw; positivity
  have h4 : 0 < pw A C a b 1 4 := by unfold pw; positivity
  have : 0 < 8*n4 (pw A C a b 1) := by rw [e]; positivity
  linarith

/-- Two nodes `a, 1` only: `5 (H₅ - (a+1) H₄) = (p₁ - a - 1) H₄` once `H₃ = 0`. -/
theorem twoNodes {p : ℕ → ℝ} {a : ℝ} (h : n3 p = 0) (r3 : p 3 = (a+1)*p 2 - a*p 1)
    (r4 : p 4 = (a+1)*p 3 - a*p 2) (r5 : p 5 = (a+1)*p 4 - a*p 3) :
    5*n5 p = (p 1 + 4*(a+1))*n4 p := by
  have h3 : p 1*n2 p + p 2*p 1 + p 3 = 0 := by unfold n3 at h; linarith only [h]
  have h4 : 4*n4 p = p 2*n2 p + p 3*p 1 + p 4 := by unfold n4; rw [h]; ring
  have h5 : 5*n5 p = p 1*n4 p + p 3*n2 p + p 4*p 1 + p 5 := by unfold n5; rw [h]; ring
  linear_combination h5 - (a+1)*h4 + n2 p*r3 + p 1*r4 + r5 - a*h3

theorem cont45 {q : ℝ → ℕ → ℝ} {S : Set ℝ} (h : ∀ k, ContinuousOn (fun b => q b k) S) :
    ContinuousOn (fun b => n4 (q b)) S ∧ ContinuousOn (fun b => n5 (q b)) S := by
  have c1 := h 1
  have c2 := h 2
  have c3 := h 3
  have c4 := h 4
  have c5 := h 5
  have d2 : ContinuousOn (fun b => n2 (q b)) S := by unfold n2; fun_prop
  have d3 : ContinuousOn (fun b => n3 (q b)) S := by unfold n3; fun_prop
  have d4 : ContinuousOn (fun b => n4 (q b)) S := by unfold n4; fun_prop
  exact ⟨d4,by unfold n5; fun_prop⟩

/-- For real `A ≥ 1` and `A < C ≤ 4A+3` the two equations have a solution `a < 0 < b < 1 = c`. -/
theorem existsLarge {A C : ℝ} (hA : 1 ≤ A) (lt : A < C) (le : C ≤ 4*A+3) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1 ∧ Solves A C a b 1 := by
  have hC : 0 ≤ C := by linarith
  have ap : 0 < A := by linarith
  have ex : ∀ b : ℝ, ∃ a : ℝ, b ∈ Set.Icc (0:ℝ) 1 → a < 0 ∧ cub A C b a = 0 := by
    intro b
    by_cases h : b ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨a,ha⟩ := cub_root hA hC h.1 h.2
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun g => absurd g h⟩
  choose α hα using ex
  have root (b : ℝ) (h : b ∈ Set.Icc (0:ℝ) 1) : n3 (pw A C (α b) b 1) = 0 := by
    have := (hα b h).2
    rw [cub_eq] at this
    linarith only [this]
  have cont : ContinuousOn α (Set.Icc 0 1) := by
    intro b hb
    refine tendsto_order.2 ⟨fun s hs => ?_,fun s hs => ?_⟩
    · have neg : cub A C b s < 0 := by rw [← (hα b hb).2]; exact cub_mono hA hC hs
      have near : ∀ᶠ d in nhds b, cub A C d s < 0 :=
        ((cub_cont A C).comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_lt
          continuousAt_const neg
      filter_upwards [nhdsWithin_le_nhds near,self_mem_nhdsWithin] with d h1 h2
      exact cub_lt (b:=d) hA hC (by rw [(hα d h2).2]; exact h1)
    · have pos : 0 < cub A C b s := by rw [← (hα b hb).2]; exact cub_mono hA hC hs
      have near : ∀ᶠ d in nhds b, 0 < cub A C d s :=
        continuousAt_const.eventually_lt
          ((cub_cont A C).comp (continuous_id.prodMk continuous_const)).continuousAt pos
      filter_upwards [nhdsWithin_le_nhds near,self_mem_nhdsWithin] with d h1 h2
      exact cub_lt (b:=d) hA hC (by rw [(hα d h2).2]; exact h1)
  let κ : ℝ → ℝ := fun b =>
    n5 (pw A C (α b) b 1) - (α b+b+1)*n4 (pw A C (α b) b 1)
  have contK : ContinuousOn κ (Set.Icc 0 1) := by
    have h (k : ℕ) : ContinuousOn (fun b => pw A C (α b) b 1 k) (Set.Icc 0 1) := by
      unfold pw; fun_prop
    obtain ⟨h4,h5⟩ := cont45 h
    unfold κ
    fun_prop
  have at0 : 0 < κ 0 := by
    have m0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
    have h := root 0 m0
    have hp := n4_pos hA hC h
    have e := twoNodes (a:=α 0) h (by unfold pw; ring) (by unfold pw; ring) (by unfold pw; ring)
    have low : -(C/A) < α 0 := by
      apply cub_lt (b:=0) hA hC
      rw [(hα 0 m0).2]
      have hr : A*(C/A) = C := mul_div_cancel₀ _ ap.ne'
      have r1 : 1 < C/A := (one_lt_div ap).mpr lt
      generalize C/A = r at hr r1
      have hu : (A+1)*(-r)+2*0+(C+1) = 1-r := by linear_combination -hr
      have hq : (A+1)*(-r)^3+2*0^3+(C+1) < 0 := by
        have e3 : (A+1)*(-r)^3+2*0^3+(C+1) = C*(1-r^2)+(1-r^3) := by
          linear_combination (-r^2)*hr
        have r2 : 1 < r^2 := by nlinarith
        have r3 : 1 < r^3 := by nlinarith
        have : 0 ≤ C*(r^2-1) := mul_nonneg hC (by linarith)
        rw [e3]; linarith only [this,r3]
      have hp : 0 < (A+1)*(-r)^2+2*0^2+(C+1) := by positivity
      unfold cub
      rw [hu]
      have t1 : (1-r)^3 < 0 := Odd.pow_neg (by decide) (by linarith)
      have t2 := mul_neg_of_neg_of_pos (show 1-r < 0 by linarith) hp
      linarith only [t1,t2,hq]
    have sg : 0 < A*α 0 + C := by
      have := mul_lt_mul_of_pos_left low ap
      rw [mul_neg,mul_div_cancel₀ _ ap.ne'] at this
      linarith only [this]
    have e1 : pw A C (α 0) 0 1 1 = (A+1)*α 0+C+1 := by unfold pw; ring
    rw [e1] at e
    have : 5*κ 0 = (A*α 0+C)*n4 (pw A C (α 0) 0 1) := by
      unfold κ; linear_combination e
    have := mul_pos sg hp
    linarith
  have at1 : κ 1 < 0 := by
    have m1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
    have h := root 1 m1
    have hp := n4_pos hA hC h
    have e := twoNodes (a:=α 1) h (by unfold pw; ring) (by unfold pw; ring) (by unfold pw; ring)
    have high : α 1 < -((C-3)/A) := by
      have ht : A*((C-3)/A) = C-3 := mul_div_cancel₀ _ ap.ne'
      have t4 : (C-3)/A ≤ 4 := (div_le_iff₀ ap).mpr (by linarith)
      generalize (C-3)/A = t at ht t4
      rcases lt_or_ge t 0 with neg|t0
      · linarith [(hα 1 m1).1]
      · apply cub_lt (b:=1) hA hC
        rw [(hα 1 m1).2]
        have ec : C = A*t+3 := by linarith only [ht]
        have e3 : cub A C 1 (-t) = 5*A*(t*(4-t)*(t+1)) + 6*(56-21*t+6*t^2-t^3) := by
          rw [ec]; unfold cub; ring
        have p1 : 0 ≤ A*(t*(4-t)*(t+1)) :=
          mul_nonneg ap.le (mul_nonneg (mul_nonneg t0 (by linarith)) (by linarith))
        have p2 : 0 < 56-21*t+6*t^2-t^3 := by
          have : 0 ≤ (4-t)*((t-1)^2+12) := mul_nonneg (by linarith) (by positivity)
          linarith only [this]
        rw [e3]; linarith only [p1,p2]
    have sg : A*α 1 + C - 3 < 0 := by
      have := mul_lt_mul_of_pos_left high ap
      rw [mul_neg,mul_div_cancel₀ _ ap.ne'] at this
      linarith only [this]
    have e1 : pw A C (α 1) 1 1 1 = (A+1)*α 1+C+3 := by unfold pw; ring
    rw [e1] at e
    have : 5*κ 1 = (A*α 1+C-3)*n4 (pw A C (α 1) 1 1) := by
      unfold κ; linear_combination e
    have := mul_neg_of_neg_of_pos sg hp
    linarith
  obtain ⟨b,hb,e⟩ := intermediate_value_Ioo' zero_le_one contK ⟨at1,at0⟩
  have mb : b ∈ Set.Icc (0:ℝ) 1 := ⟨hb.1.le,hb.2.le⟩
  exact ⟨α b,b,(hα b mb).1,hb.1,hb.2,root b mb,sub_eq_zero.mp e⟩

/-! ## 10. What a critical point must satisfy -/

/-- The signs `+,-,+` of the three slopes. -/
theorem slopeSigns {x : List ℝ} {a b c L : ℝ} (ab : a < b) (bc : b < c)
    (ha : poly x 2 L a = 0) (hb : poly x 2 L b = 0) (hc : poly x 2 L c = 0) :
    0 < delta x 2 L a ∧ delta x 2 L b < 0 ∧ 0 < delta x 2 L c := by
  have spread (w : List ℝ) : 0 ≤ 2*hom w 2 - (hom w 1)^2 := by
    induction w with
    | nil => norm_num [hom]
    | cons z w h =>
      change 0 ≤ 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2
      rw [start]
      linarith [sq_nonneg z]
  have sp : 0 < 2*hom (c::b::a::x) 2 - (hom (c::b::a::x) 1)^2 := by
    have h := spread x
    have pp : 0 < a^2+b^2+c^2 := by
      by_cases hz : a = 0
      · have : 0 < b := by linarith
        positivity
      · positivity
    norm_num [hom,horner,start]
    linarith
  have q (z : ℝ) : 0 < hom (z::c::b::a::x) 2 := by
    let y := c::b::a::x
    change 0 < z*(z*hom y 0+hom y 1)+hom y 2
    rw [start]
    change 0 < 2*hom y 2 - (hom y 1)^2 at sp
    linarith only [sp,sq_nonneg z,sq_nonneg (z+hom y 1)]
  have ac := ab.trans bc
  obtain ⟨da,db,dc⟩ := rootSlopes ab bc ha hb hc
  refine ⟨?_,?_,?_⟩
  · rw [da]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr ac)) (q a)
  · rw [db]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr bc)) (q b)
  · rw [dc]
    exact mul_pos (mul_pos (sub_pos.mpr ac) (sub_pos.mpr bc)) (q c)

theorem distinctTerm {x : List ℝ} {L z t : ℝ} (neq : t ≠ z)
    (rz : poly x 2 L z = 0) (rt : poly x 2 L t = 0) : term (z::x) 4 t = t*L := by
  have pz : hom (z::x) 5 - L*z = 0 := rz
  unfold poly at rt
  rw [peel x z t 4] at rt
  have h := (mul_eq_zero.mp (show (t-z)*(horner (hom (z::x)) 4 t-L) = 0 by
      linarith only [pz,rt])).resolve_left (sub_ne_zero.mpr neq)
  unfold term
  rw [sub_eq_zero.mp h]

theorem sameTerm (x : List ℝ) (L z : ℝ) :
    term (z::x) 4 z = z*(delta x 2 L z+L) := by
  unfold term delta
  rw [repeated x z 4,sub_add_cancel]

/-- Euler's formula at each level: `(r+1) z δ(z) = L (4z - σ)`, `r` the multiplicity of `z`. -/
theorem levelLaws {x : List ℝ} {a b c A C L : ℝ} (freq : blocks x a b c A C)
    (ab : a < b) (bc : b < c)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0) :
    (A+1)*a*delta x 2 L a = L*(4*a-(A*a+b+C*c)) ∧
    2*b*delta x 2 L b = L*(4*b-(A*a+b+C*c)) ∧
    (C+1)*c*delta x 2 L c = L*(4*c-(A*a+b+C*c)) := by
  have law (t : ℝ) (rt : poly x 2 L t = 0) :
      term (t::x) 4 t + (A * term (t::x) 4 a + term (t::x) 4 b + C * term (t::x) 4 c) =
        5*(L*t) := by
    have h := eulerSum (t::x) 4
    have e : hom (t::x) (4+1) = L*t := sub_eq_zero.mp rt
    rw [tally,freq,e] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have ac := ab.trans bc
  refine ⟨?_,?_,?_⟩
  · have h := law a ra
    rw [sameTerm x L a,distinctTerm ab.ne' ra rb,distinctTerm ac.ne' ra rc] at h
    linarith only [h]
  · have h := law b rb
    rw [sameTerm x L b,distinctTerm ab.ne rb ra,distinctTerm bc.ne' rb rc] at h
    linarith only [h]
  · have h := law c rc
    rw [sameTerm x L c,distinctTerm ac.ne rc ra,distinctTerm bc.ne rc rb] at h
    linarith only [h]

/-- `6 H₃ = 0` in power sums. -/
theorem cubicZero {x : List ℝ} {a b c A C L : ℝ} (freq : blocks x a b c A C)
    (ab : a < b) (bc : b < c)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0) :
    ((A+1)*a+2*b+(C+1)*c)^3 +
      3*((A+1)*a+2*b+(C+1)*c)*((A+1)*a^2+2*b^2+(C+1)*c^2) +
      2*((A+1)*a^3+2*b^3+(C+1)*c^3) = 0 := by
  have h : hom (c::b::a::x) 3 = 0 := (balances ab bc ra rb rc).2.1
  rw [(newton freq).1] at h
  unfold n3 n2 pw at h
  linear_combination 6*h

/-- If the total `σ = Aa+b+Cc` is positive then `0 < b`, `4b < σ < 4c` and `c < -a`. -/
theorem positiveTotal {a b c A C L db dc : ℝ} (hA : 0 < A) (hC : 0 < C) (bc : b < c)
    (hl : 0 < L) (hb : db < 0) (hc : 0 < dc)
    (mid : 2*b*db = L*(4*b-(A*a+b+C*c))) (right : (C+1)*c*dc = L*(4*c-(A*a+b+C*c)))
    (cubic : ((A+1)*a+2*b+(C+1)*c)^3 +
      3*((A+1)*a+2*b+(C+1)*c)*((A+1)*a^2+2*b^2+(C+1)*c^2) +
      2*((A+1)*a^3+2*b^3+(C+1)*c^3) = 0)
    (tot : 0 < A*a+b+C*c) :
    0 < b ∧ 4*b < A*a+b+C*c ∧ A*a+b+C*c < 4*c ∧ c < -a := by
  have pb : 0 < b := by
    by_contra! h
    have h1 : 0 ≤ 2*b*db := mul_nonneg_of_nonpos_of_nonpos (by linarith) hb.le
    have h2 : L*(4*b-(A*a+b+C*c)) < 0 := mul_neg_of_pos_of_neg hl (by linarith)
    linarith only [h1,h2,mid]
  have pc : 0 < c := pb.trans bc
  have low : 4*b < A*a+b+C*c := by
    have h1 : L*(4*b-(A*a+b+C*c)) < 0 := by
      rw [← mid]; exact mul_neg_of_pos_of_neg (by linarith) hb
    by_contra! h
    exact absurd h1 (not_lt.mpr (mul_nonneg hl.le (by linarith)))
  have high : A*a+b+C*c < 4*c := by
    have h1 : 0 < L*(4*c-(A*a+b+C*c)) := by rw [← right]; positivity
    linarith only [(pos_iff_pos_of_mul_pos h1).mp hl]
  refine ⟨pb,low,high,?_⟩
  by_contra! h
  have hu : 0 < (A+1)*a+2*b+(C+1)*c := by linarith
  have hP : 0 < (A+1)*a^2+2*b^2+(C+1)*c^2 := by positivity
  have hQ : 0 < (A+1)*a^3+2*b^3+(C+1)*c^3 := by
    have h3 : 0 < b^3 := by positivity
    rcases le_or_gt 0 a with a0|a0
    · positivity
    · have g : 0 ≤ (A+1)*((-a)*(c^2-a^2)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by nlinarith))
      have k : 0 < c^2*((A+1)*a+(C+1)*c) := mul_pos (by positivity) (by linarith)
      linarith only [g,k,h3]
  have t1 : 0 < ((A+1)*a+2*b+(C+1)*c)^3 := by positivity
  have t2 := mul_pos hu hP
  linarith only [cubic,t1,t2,hQ]

/-- The polynomial inequality behind the bound, with `c = 1`, `t = -a` and `σ = At+b+C` negated. -/
theorem noSolution {A C a b : ℝ} (hA : 1 ≤ A) (big : 4*A+4 ≤ C) (pb : 0 < b)
    (low : 4*b < A*a+b+C) (high : A*a+b+C < 4) (out : a < -1) : cub A C b a ≠ 0 := by
  intro h
  obtain ⟨t,rfl⟩ : ∃ t, a = -t := ⟨-a,by ring⟩
  obtain ⟨s,hs⟩ : ∃ s, C = A*t+s-b := ⟨C-A*t+b,by ring⟩
  have s4 : s < 4 := by linarith
  have bs : 4*b < s := by linarith
  have key : 4-s+b ≤ A*(t-4) := by linarith
  have t4 : 4 < t := by
    have : 0 < A*(t-4) := by linarith
    linarith only [(pos_iff_pos_of_mul_pos this).mp (by linarith)]
  let G : ℝ → ℝ := fun s => (s+1+b-t)^3 + 3*(s+1+b-t)*(t^2+2*b^2+s-b+1) +
    2*(s-b+1-t^3+2*b^3)
  have e : cub A C b (-t) = G s - t*(t+1)*(A*(5*t-5-3*b-3*s)) := by
    rw [hs]; unfold cub G; ring
  have tt : 0 < t*(t+1) := by positivity
  have k1 : 5*(4-s+b) ≤ A*(5*t-5-3*b-3*s) := by
    have : 0 ≤ A*(15-3*b-3*s) := mul_nonneg (by linarith) (by linarith)
    linarith only [this,key]
  have k2 := mul_le_mul_of_nonneg_left k1 tt.le
  have g4 : G s ≤ G 4 := by
    have d : G 4 - G s = (4-s)*(((5+b-t)^2+(5+b-t)*(s+1+b-t)+(s+1+b-t)^2) +
        3*(t^2+2*b^2+5-b) + 3*(s+1+b-t) + 2) := by unfold G; ring
    have p : 0 ≤ ((5+b-t)^2+(5+b-t)*(s+1+b-t)+(s+1+b-t)^2) +
        3*(t^2+2*b^2+5-b) + 3*(s+1+b-t) + 2 := by
      generalize s+1+b-t = u
      generalize 5+b-t = v
      nlinarith [sq_nonneg (v+u/2),sq_nonneg (u+2),sq_nonneg b,sq_nonneg t]
    have := mul_nonneg (show 0 ≤ 4-s by linarith) p
    linarith only [this,d]
  have last : G 4 < 5*(t*(t+1))*b := by
    obtain ⟨w,rfl⟩ : ∃ w, t = 4+w := ⟨t-4,by ring⟩
    have w0 : 0 < w := by linarith
    have b1 : 0 < 1-b := by linarith
    have d : 5*((4+w)*(4+w+1))*b - G 4 = 6*w^3 + (41+(1-b))*w^2 + 3*w*(3*b^2+8*b+46) +
        (37+39*b+6*(1-b)*(1+b)+11*(1-b)*(1+b+b^2)) := by unfold G; ring
    have p : 0 < 6*w^3 + (41+(1-b))*w^2 + 3*w*(3*b^2+8*b+46) +
        (37+39*b+6*(1-b)*(1+b)+11*(1-b)*(1+b+b^2)) := by positivity
    linarith only [p,d]
  have m : 0 ≤ t*(t+1)*(4-s) := mul_nonneg tt.le (by linarith)
  linarith only [h,e,k2,g4,last,m]

/-- Consequences of being critical when the multiplicity of `c` exceeds that of `a`. -/
theorem shape {x : List ℝ} {a b c A C L : ℝ} (freq : blocks x a b c A C)
    (hA : 1 ≤ A) (hAC : A+1 ≤ C) (ab : a < b) (bc : b < c) (r : Rows x a b c L) :
    0 < b ∧ 4*b < A*a+b+C*c ∧ A*a+b+C*c < 4*c ∧ c < -a := by
  have ra : poly x 2 L a = 0 := sub_eq_zero.mpr r.1
  have rb : poly x 2 L b = 0 := sub_eq_zero.mpr r.2.1
  have rc : poly x 2 L c = 0 := sub_eq_zero.mpr r.2.2
  have hl := multiplierPos ab bc ra rb rc
  have cub0 := cubicZero freq ab bc ra rb rc
  obtain ⟨pa,pb,pc⟩ := slopeSigns ab bc ra rb rc
  obtain ⟨la,lb,lc⟩ := levelLaws freq ab bc ra rb rc
  have hA' : 0 < A := by linarith
  have hC' : 0 < C := by linarith
  rcases lt_trichotomy (A*a+b+C*c) 0 with neg|zero|pos
  · exfalso
    have k := positiveTotal (a:=-c) (b:=-b) (c:=-a) (A:=C) (C:=A) (L:=L) (db:=delta x 2 L b)
      (dc:=delta x 2 L a) hC' hA' (by linarith) hl pb pa (by linear_combination -lb)
      (by linear_combination -la) (by linear_combination -cub0) (by linarith)
    have h1 : 0 < c+a := by linarith [k.2.2.2]
    have h2 : 0 < c := by linarith
    have h3 : 0 ≤ (C-A-1)*c := mul_nonneg (by linarith) h2.le
    have h4 : 0 < A*(c+a) := mul_pos hA' h1
    linarith only [neg,h1,h3,h4,ab]
  · exfalso
    have hb : b = 0 := by
      rw [zero,sub_zero] at lb
      have : b*(4*L-2*delta x 2 L b) = 0 := by linear_combination -lb
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    have := (zeroRigidity freq hA (by linarith) ab bc hl ra rb rc (by rw [hb]; ring)).2.2
    linarith
  · exact positiveTotal hA' hC' bc hl pb pc lb lc cub0 pos

/-- For real multiplicities `A ≥ 1` and `C ≥ 4A+4` there is no critical point. -/
theorem upperBound {x : List ℝ} {a b c A C L : ℝ} (freq : blocks x a b c A C)
    (hA : 1 ≤ A) (big : 4*A+4 ≤ C) (ab : a < b) (bc : b < c) (r : Rows x a b c L) : False := by
  obtain ⟨pb,low,high,out⟩ := shape freq hA (by linarith) ab bc r
  have pc : 0 < c := pb.trans bc
  have cub0 := cubicZero freq ab bc (sub_eq_zero.mpr r.1) (sub_eq_zero.mpr r.2.1)
    (sub_eq_zero.mpr r.2.2)
  have ea : a = c*(a/c) := (mul_div_cancel₀ a pc.ne').symm
  have eb : b = c*(b/c) := (mul_div_cancel₀ b pc.ne').symm
  generalize a/c = p at ea
  generalize b/c = q at eb
  subst ea eb
  have cancel {y : ℝ} (h : 0 < c*y) : 0 < y := (pos_iff_pos_of_mul_pos h).mp pc
  refine noSolution (A:=A) (C:=C) (a:=p) (b:=q) hA big (cancel pb) ?_ ?_ ?_ ?_
  · linarith only [cancel (show 0 < c*(A*p+q+C-4*q) by linarith only [low])]
  · linarith only [cancel (show 0 < c*(4-(A*p+q+C)) by linarith only [high])]
  · linarith only [cancel (show 0 < c*(-p-1) by linarith only [out])]
  · have : c^3*cub A C q p = 0 := by unfold cub; linear_combination cub0
    exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-! ## 11. The classification -/

theorem blocksSwap {x : List ℝ} {a b c A C : ℝ} (f : blocks x a b c A C) :
    blocks (x.map (fun z => (-1)*z)) (-c) (-b) (-a) C A := by
  intro g
  have e (y : List ℝ) : tally g (y.map (fun z => (-1)*z)) = tally (fun z => g ((-1)*z)) y := by
    induction y with
    | nil => rfl
    | cons z y ih => simp only [List.map_cons,tally,ih]
  rw [e,f]
  simp only [neg_mul,one_mul]
  ring

/-- Necessity, for any arrangement of the entries. -/
theorem necessary {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) {a b c : ℝ} (ab : a < b) (bc : b < c)
    {x : List ℝ} (f : blocks x a b c A C) (unit : (A:ℝ)*a^2+b^2+C*c^2 = 1)
    (s : Stationary x) : C ≤ 4*A+3 ∧ A ≤ 4*C+3 := by
  have wa : (1:ℝ) ≤ A := by exact_mod_cast hA
  have wc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have r := forced f (by linarith) (by linarith) unit s
  constructor
  · by_contra! h
    have : (4:ℝ)*A+4 ≤ C := by exact_mod_cast h
    exact upperBound f wa this ab bc r
  · by_contra! h
    have : (4:ℝ)*C+4 ≤ A := by exact_mod_cast h
    have r' := rowsScale (-1) r
    refine upperBound (blocksSwap f) wc this (neg_lt_neg bc) (neg_lt_neg ab)
      (L:=(-1)^4*(6*hom x 6)) ⟨?_,?_,?_⟩
    · simpa using r'.2.2
    · simpa using r'.2.1
    · simpa using r'.1

/-- Sufficiency, with the levels in the sorted order. -/
theorem sufficient {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) (h1 : C ≤ 4*A+3) (h2 : A ≤ 4*C+3) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ (A:ℝ)*a^2+b^2+C*c^2 = 1 ∧ Stationary (pattern A C a b c) := by
  have wa : (1:ℝ) ≤ A := by exact_mod_cast hA
  have wc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have fin {a b c : ℝ} (ab : a < b) (bc : b < c) (s : Solves A C a b c) :
      ∃ a b c : ℝ, a < b ∧ b < c ∧ (A:ℝ)*a^2+b^2+C*c^2 = 1 ∧
        Stationary (pattern A C a b c) := by
    obtain ⟨r,pr,un,st⟩ := realise hA ab s
    exact ⟨r*a,r*b,r*c,mul_lt_mul_of_pos_left ab pr,mul_lt_mul_of_pos_left bc pr,un,st⟩
  rcases lt_trichotomy A C with lt|eq|gt
  · obtain ⟨a,b,na,pb,b1,s⟩ := existsLarge (C:=(C:ℝ)) wa (by exact_mod_cast lt) (by exact_mod_cast h1)
    exact fin (na.trans pb) b1 s
  · subst eq
    refine fin (a:=-1) (b:=0) (c:=1) (by norm_num) (by norm_num) ?_
    have p1 : pw A A (-1) 0 1 1 = 0 := by unfold pw; ring
    have p3 : pw A A (-1) 0 1 3 = 0 := by unfold pw; ring
    have p5 : pw A A (-1) 0 1 5 = 0 := by unfold pw; ring
    have z3 : n3 (pw A A (-1) 0 1) = 0 := by unfold n3; rw [p1,p3]; ring
    refine ⟨z3,?_⟩
    unfold n5; rw [z3,p1,p3,p5]; ring
  · obtain ⟨a,b,na,pb,b1,s⟩ := existsLarge (C:=(A:ℝ)) wc (by exact_mod_cast gt) (by exact_mod_cast h2)
    exact fin (neg_lt_neg b1) (neg_lt_neg (na.trans pb)) s.flip

/-- A list whose entries are `A` copies of `a`, one `b` and `C` copies of `c`, in any order. -/
def Arranged (A C : ℕ) (a b c : ℝ) (x : List ℝ) : Prop := x.Perm (pattern A C a b c)

theorem tallySum (g : ℝ → ℝ) (x : List ℝ) : tally g x = (x.map g).sum := by
  induction x with
  | nil => rfl
  | cons z x ih => simp only [tally,ih,List.map_cons,List.sum_cons]

theorem blocksArranged {A C : ℕ} {a b c : ℝ} {x : List ℝ} (h : Arranged A C a b c x) :
    blocks x a b c A C := by
  intro g
  rw [tallySum,(h.map g).sum_eq,← tallySum]
  exact blocksPattern A C a b c g

/-- The classification: a critical point of `h₆` on the unit sphere with levels `a < b < c`
of multiplicities `A, 1, C` exists exactly when `C ≤ 4A+3` and `A ≤ 4C+3`. -/
theorem classification {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) :
    (∃ (x : List ℝ) (a b c : ℝ), a < b ∧ b < c ∧ Arranged A C a b c x ∧
      (A:ℝ)*a^2+b^2+C*c^2 = 1 ∧ Stationary x) ↔ C ≤ 4*A+3 ∧ A ≤ 4*C+3 := by
  constructor
  · rintro ⟨x,a,b,c,ab,bc,h,unit,s⟩
    exact necessary hA hC ab bc (blocksArranged h) unit s
  · rintro ⟨h1,h2⟩
    obtain ⟨a,b,c,ab,bc,unit,s⟩ := sufficient hA hC h1 h2
    exact ⟨_,a,b,c,ab,bc,List.Perm.refl _,unit,s⟩

/-- The shape of every such point when `A < C`. -/
theorem levels {A C : ℕ} (hA : 1 ≤ A) (lt : A < C) {a b c : ℝ} (ab : a < b) (bc : b < c)
    {x : List ℝ} (h : Arranged A C a b c x) (unit : (A:ℝ)*a^2+b^2+C*c^2 = 1)
    (s : Stationary x) :
    a < 0 ∧ 0 < b ∧ c < -a ∧ 4*b < A*a+b+C*c ∧ A*a+b+C*c < 4*c := by
  have wa : (1:ℝ) ≤ A := by exact_mod_cast hA
  have wc : (A:ℝ)+1 ≤ C := by exact_mod_cast lt
  have f := blocksArranged h
  obtain ⟨pb,low,high,out⟩ :=
    shape f wa wc ab bc (forced f (by linarith) (by linarith) unit s)
  exact ⟨by linarith,pb,out,low,high⟩

end
end OAMD.Levels
