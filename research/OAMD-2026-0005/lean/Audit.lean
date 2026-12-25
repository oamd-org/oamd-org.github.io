import Main
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The main statements, written again with fresh definitions.

`h x n` is defined here from scratch by the rule `h(z,x)_n = z h(z,x)_{n-1} + h(x)_n`.
Multiplicities are natural numbers, given by a permutation of an explicit list.
Slopes, the determinant factor and the quadratic form are written out in full.
-/

namespace DegreeSix
noncomputable section

/-- Complete homogeneous symmetric polynomials of a list. -/
def h : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | z::x, n+1 => z * h (z::x) n + h x (n+1)

example (x y : ℝ) : h [x,y] 2 = x^2 + x*y + y^2 := by
  norm_num [h]; ring

/-- The derivative of `t ↦ h₅(t, x) - L t`. -/
def slope (x : List ℝ) (L t : ℝ) :=
  5*t^4 + 4*h x 1*t^3 + 3*h x 2*t^2 + 2*h x 3*t + h x 4 - L

theorem h_zero (x : List ℝ) : h x 0 = 1 := by cases x <;> rw [h]

theorem h_eq (x : List ℝ) (n : ℕ) : h x n = OAMD.Split.hom x n := by
  induction x generalizing n with
  | nil => cases n <;> simp [h,OAMD.Split.hom]
  | cons z x ih =>
    induction n with
    | zero => exact (h_zero (z::x)).trans (OAMD.Split.start (z::x)).symm
    | succ n prev =>
      rw [h,prev,ih]
      rfl

theorem slope_is_derivative (x : List ℝ) (L t : ℝ) :
    HasDerivAt (fun s => h (s::x) 5 - L*s) (slope x L t) t := by
  have e : (fun s => h (s::x) 5 - L*s) = fun s : ℝ =>
      s^5 + h x 1*s^4 + h x 2*s^3 + h x 3*s^2 + h x 4*s^1 + h x 5 - L*s^1 := by
    funext s
    simp only [h]
    ring
  rw [e]
  have d := ((((((hasDerivAt_pow 5 t).add ((hasDerivAt_pow 4 t).const_mul (h x 1))).add
    ((hasDerivAt_pow 3 t).const_mul (h x 2))).add ((hasDerivAt_pow 2 t).const_mul (h x 3))).add
    ((hasDerivAt_pow 1 t).const_mul (h x 4))).add_const (h x 5)).sub
    ((hasDerivAt_pow 1 t).const_mul L)
  convert d using 1
  unfold slope
  norm_num
  ring

theorem slope_eq (x : List ℝ) (L t : ℝ) : OAMD.Split.delta x 2 L t = slope x L t := by
  unfold slope
  rw [h_eq,h_eq,h_eq,h_eq]
  norm_num [OAMD.Split.delta,OAMD.Split.formalD,OAMD.Split.horner,OAMD.Split.start]
  ring

theorem outer_eq (L w d : ℝ) : L/OAMD.Split.outer w d = w*L/((w+1)*d) := by
  unfold OAMD.Split.outer
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem tally_eq (f : ℝ → ℝ) (x : List ℝ) : OAMD.Split.tally f x = (x.map f).sum := by
  induction x with
  | nil => rfl
  | cons z x ih => simp only [OAMD.Split.tally,ih,List.map_cons,List.sum_cons]

theorem blocks_of_perm {x : List ℝ} {a b c : ℝ} {A C : ℕ}
    (hx : x.Perm (List.replicate A a ++ b :: List.replicate C c)) :
    OAMD.Split.blocks x a b c A C := by
  intro f
  rw [tally_eq,(hx.map f).sum_eq]
  simp
  ring

/-- `x` is a critical point of `h₆` on the sphere through `x`: the derivative vanishes
along every line `x + t v` whose velocity `v` is orthogonal to `x`.
A pair in `w` is an entry of `x` together with its velocity. -/
def CriticalPoint (x : List ℝ) : Prop :=
  ∀ w : List (ℝ × ℝ), w.map Prod.fst = x → (w.map (fun p => p.1*p.2)).sum = 0 →
    HasDerivAt (fun t : ℝ => h (w.map (fun p => p.1 + t*p.2)) 6) 0 0

/-- The full statement for critical points on the unit sphere. -/
theorem main {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) {a b c : ℝ} (ab : a < b) (bc : b < c)
    {x : List ℝ} (hx : x.Perm (List.replicate A a ++ b :: List.replicate C c))
    (unit : (x.map (fun z => z^2)).sum = 1) (crit : CriticalPoint x) :
    let L := 6 * h x 6
    let da := slope x L a
    let db := slope x L b
    let dc := slope x L c
    let R := 1/da + 1/db + 1/dc
    let F := 1 + A*L/((A+1)*da) + L/(2*db) + C*L/((C+1)*dc)
    0 < L ∧ 0 < da ∧ db < 0 ∧ 0 < dc ∧
    -1/2 ≤ L*R ∧ (L*R = -1/2 ↔ b = 0 ∧ a = -c ∧ A = C) ∧
    3/4 ≤ F ∧ (F = 3/4 ↔ b = 0 ∧ a = -c ∧ A = 1 ∧ C = 1) ∧
    ∃ u v w : ℝ, a*u + b*v + c*w = 0 ∧
      ((A+1)*da/A)*u^2 + (2*db)*v^2 + ((C+1)*dc/C)*w^2 + L*(u+v+w)^2 < 0 := by
  have f := blocks_of_perm hx
  have u : (A:ℝ)*a^2 + b^2 + (C:ℝ)*c^2 = 1 := by
    rw [← tally_eq,f] at unit
    exact unit
  have s : OAMD.Split.Stationary x := by
    intro w hw ht
    have e := crit w hw (by simpa [OAMD.Split.dotV,mul_comm] using ht)
    simp only [h_eq] at e
    exact e
  have r := OAMD.Split.criticalSix f (by exact_mod_cast hA) (by exact_mod_cast hC) ab bc u s
  simp only [slope_eq,outer_eq,← h_eq,Nat.cast_inj,Nat.cast_eq_one] at r
  obtain ⟨hl,pa,pb,pc,low,eqR,lowF,eqF,neg⟩ := r
  rw [← eq_neg_iff_add_eq_zero] at eqR eqF
  exact ⟨hl,pa,pb,pc,low,eqR,lowF,eqF,neg⟩

/-- Strictness in the asymmetric case, the range of the published prediction. -/
theorem asymmetric {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) (ne : A ≠ C)
    {a b c : ℝ} (ab : a < b) (bc : b < c)
    {x : List ℝ} (hx : x.Perm (List.replicate A a ++ b :: List.replicate C c))
    (unit : (x.map (fun z => z^2)).sum = 1) (crit : CriticalPoint x) :
    let L := 6 * h x 6;
    -1/2 < L*(1/slope x L a + 1/slope x L b + 1/slope x L c) ∧
    3/4 < 1 + A*L/((A+1)*slope x L a) + L/(2*slope x L b) + C*L/((C+1)*slope x L c) := by
  obtain ⟨_,_,_,_,low,eqR,lowF,eqF,_⟩ := main hA hC ab bc hx unit crit
  exact ⟨lt_of_le_of_ne low (fun e => ne (eqR.mp e.symm).2.2),
    lt_of_le_of_ne lowF (fun e => ne ((eqF.mp e.symm).2.2.1.trans (eqF.mp e.symm).2.2.2.symm))⟩

/-- The version without normalization: only the three root equations are used. -/
example {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) {a b c L : ℝ} (ab : a < b) (bc : b < c)
    {x : List ℝ} (hx : x.Perm (List.replicate A a ++ b :: List.replicate C c))
    (ra : h (a::x) 5 = L*a) (rb : h (b::x) 5 = L*b) (rc : h (c::x) 5 = L*c) :
    0 < L ∧ -1/2 ≤ L*(1/slope x L a + 1/slope x L b + 1/slope x L c) := by
  rw [h_eq] at ra rb rc
  have pa : OAMD.Split.poly x 2 L a = 0 := sub_eq_zero.mpr ra
  have pb : OAMD.Split.poly x 2 L b = 0 := sub_eq_zero.mpr rb
  have pc : OAMD.Split.poly x 2 L c = 0 := sub_eq_zero.mpr rc
  have hl := OAMD.Split.multiplierPos ab bc pa pb pc
  have r := (OAMD.Split.sharpCriticalSix (blocks_of_perm hx) (by exact_mod_cast hA)
    (by exact_mod_cast hC) ab bc hl pa pb pc).1
  simp only [slope_eq] at r
  exact ⟨hl,r⟩

/-- The moment theorem with real weights, written without any named definition. -/
example {a b c U V W L : ℝ} (hU : 2 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W)
    (ab : a < b) (bc : b < c) (hl : 0 < L) :
    let u := U*a + V*b + W*c
    let P := U*a^2 + V*b^2 + W*c^2
    let q := fun z : ℝ => (P + z^2 + (z+u)^2)/2
    U*(a*q a) + V*(b*q b) + W*(c*q c) = 0 →
    U*(a^2*q a) + V*(b^2*q b) + W*(c^2*q c) = 4*L →
    U*(a^3*q a) + V*(b^3*q b) + W*(c^3*q c) = (5*(a+b+c) - u)*L →
    let R := 1/((a-b)*(a-c)*q a) + 1/((b-c)*(b-a)*q b) + 1/((c-a)*(c-b)*q c);
    -1/2 ≤ L*R ∧ (L*R = -1/2 ↔ a*b*c = 0) := by
  intro u P q m1 m2 m3
  exact OAMD.Sextic.interpolateSix (u:=u) (P:=P) hU hV hW ab bc hl rfl rfl m1 m2 m3

/-- The hypotheses of `main` can be met: `(-r, 0, r)` with `r² = 1/2` is such a point. -/
example {r : ℝ} (pos : 0 < r) (sq : r^2 = 1/2) :
    -r < 0 ∧ 0 < r ∧
    ([-r,0,r] : List ℝ).Perm (List.replicate 1 (-r) ++ 0 :: List.replicate 1 r) ∧
    (([-r,0,r] : List ℝ).map (fun z => z^2)).sum = 1 ∧ CriticalPoint [-r,0,r] := by
  have hx : ([-r,0,r] : List ℝ).Perm (List.replicate 1 (-r) ++ 0 :: List.replicate 1 r) :=
    List.Perm.refl _
  refine ⟨by linarith,pos,hx,?_,?_⟩
  · norm_num
    linarith only [sq]
  · have f := blocks_of_perm hx
    have rows : OAMD.Split.Rows [-r,0,r] (-r) 0 r (3/4) := by
      refine ⟨?_,?_,?_⟩
      all_goals norm_num [OAMD.Split.hom,OAMD.Split.horner]
      all_goals linarith only [congrArg (fun v => r*v) sq,congrArg (fun v => r^3*v) sq]
    intro w hw ht
    have e := OAMD.Split.ofRows f rows w hw
      (by simpa [OAMD.Split.dotV,mul_comm] using ht)
    simp only [h_eq]
    exact e

#print axioms OAMD.Sextic.interpolateSix
#print axioms OAMD.Split.sharpCriticalSix
#print axioms OAMD.Split.equalitySix
#print axioms OAMD.Split.sexticDescent
#print axioms OAMD.Split.multiplierPos
#print axioms OAMD.Split.stationaryIff
#print axioms OAMD.Split.criticalSix
#print axioms main
#print axioms asymmetric

end
end DegreeSix
