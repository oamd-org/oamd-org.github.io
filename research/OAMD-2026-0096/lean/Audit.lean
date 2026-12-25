import Main

/-!
The main statements, written again with fresh definitions.

`h x n` is defined here from scratch by the rule `h(z,x)_n = z h(z,x)_{n-1} + h(x)_n`.
Multiplicities are natural numbers, given by a permutation of an explicit list.
-/

namespace DegreeSixLevels
noncomputable section

/-- Complete homogeneous symmetric polynomials of a list. -/
def h : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | z::x, n+1 => z * h (z::x) n + h x (n+1)

example (x y : ℝ) : h [x,y] 2 = x^2 + x*y + y^2 := by
  norm_num [h]; ring

example (x y : ℝ) : h [x,y] 6 =
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6 := by
  norm_num [h]; ring

theorem h_eq (x : List ℝ) (n : ℕ) : h x n = OAMD.Levels.hom x n := by
  have h_zero (x : List ℝ) : h x 0 = 1 := by cases x <;> rw [h]
  induction x generalizing n with
  | nil => cases n <;> simp [h,OAMD.Levels.hom]
  | cons z x ih =>
    induction n with
    | zero => exact (h_zero (z::x)).trans (OAMD.Levels.start (z::x)).symm
    | succ n prev =>
      rw [h,prev,ih]
      rfl

/-- `x` is a critical point of `h₆` on the sphere through `x`: the derivative vanishes
along every line `x + t v` whose velocity `v` is orthogonal to `x`.
A pair in `w` is an entry of `x` together with its velocity. -/
def CriticalPoint (x : List ℝ) : Prop :=
  ∀ w : List (ℝ × ℝ), w.map Prod.fst = x → (w.map (fun p => p.1*p.2)).sum = 0 →
    HasDerivAt (fun t : ℝ => h (w.map (fun p => p.1 + t*p.2)) 6) 0 0

/-- `x` has unit length, is critical, and consists of `A` entries `a`, one entry `b` and
`C` entries `c`, in some order, with `a < b < c`. -/
def ThreeLevelPoint (A C : ℕ) (a b c : ℝ) (x : List ℝ) : Prop :=
  a < b ∧ b < c ∧ x.Perm (List.replicate A a ++ b :: List.replicate C c) ∧
    (x.map (fun z => z^2)).sum = 1 ∧ CriticalPoint x

theorem critical_iff (x : List ℝ) : CriticalPoint x ↔ OAMD.Levels.Stationary x := by
  constructor <;> intro s w hw ht
  · have e := s w hw (by simpa [OAMD.Levels.dotV,mul_comm] using ht)
    simp only [h_eq] at e
    exact e
  · have e := s w hw (by simpa [OAMD.Levels.dotV,mul_comm] using ht)
    simp only [h_eq]
    exact e

theorem unit_iff {A C : ℕ} {a b c : ℝ} {x : List ℝ}
    (p : x.Perm (List.replicate A a ++ b :: List.replicate C c)) :
    (x.map (fun z => z^2)).sum = (A:ℝ)*a^2+b^2+C*c^2 := by
  rw [← OAMD.Levels.tallySum]
  exact OAMD.Levels.blocksArranged (A:=A) (C:=C) p (fun z => z^2)

/-- The classification. -/
theorem main {A C : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C) :
    (∃ (x : List ℝ) (a b c : ℝ), ThreeLevelPoint A C a b c x) ↔ C ≤ 4*A+3 ∧ A ≤ 4*C+3 := by
  rw [← OAMD.Levels.classification hA hC]
  constructor
  · rintro ⟨x,a,b,c,ab,bc,p,u,s⟩
    exact ⟨x,a,b,c,ab,bc,p,(unit_iff p).symm.trans u,(critical_iff x).mp s⟩
  · rintro ⟨x,a,b,c,ab,bc,p,u,s⟩
    exact ⟨x,a,b,c,ab,bc,p,(unit_iff p).trans u,(critical_iff x).mpr s⟩

/-- The position of the levels when `A < C`. -/
theorem position {A C : ℕ} (hA : 1 ≤ A) (lt : A < C) {a b c : ℝ} {x : List ℝ}
    (t : ThreeLevelPoint A C a b c x) :
    a < 0 ∧ 0 < b ∧ c < -a ∧ 4*b < A*a+b+C*c ∧ A*a+b+C*c < 4*c := by
  obtain ⟨ab,bc,p,u,s⟩ := t
  exact OAMD.Levels.levels hA lt ab bc p ((unit_iff p).symm.trans u) ((critical_iff x).mp s)

/-- For `A < C ≤ 4A+3` there is a point with `a < 0 < b < c < -a`. -/
theorem existence {A C : ℕ} (hA : 1 ≤ A) (lt : A < C) (le : C ≤ 4*A+3) :
    ∃ (x : List ℝ) (a b c : ℝ), ThreeLevelPoint A C a b c x ∧ a < 0 ∧ 0 < b ∧ b < c ∧ c < -a := by
  obtain ⟨x,a,b,c,t⟩ := (main hA (by omega)).mpr ⟨le,by omega⟩
  have p := position hA lt t
  exact ⟨x,a,b,c,t,p.1,p.2.1,t.2.1,p.2.2.1⟩

/-- The two boundary cases for `A = 1`, as a check of the statement. -/
example : (∃ (x : List ℝ) (a b c : ℝ), ThreeLevelPoint 1 7 a b c x) ∧
    ¬ ∃ (x : List ℝ) (a b c : ℝ), ThreeLevelPoint 1 8 a b c x := by
  constructor
  · exact (main (by norm_num) (by norm_num)).mpr (by norm_num)
  · intro e
    have := (main (by norm_num) (by norm_num)).mp e
    omega

#print axioms OAMD.Levels.classification
#print axioms OAMD.Levels.levels
#print axioms main
#print axioms position
#print axioms existence

end
end DegreeSixLevels
