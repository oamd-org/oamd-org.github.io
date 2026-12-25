import Main

/-!
The main statements, written again with fresh definitions.

`h x n` is defined here from scratch. Multiplicities are natural numbers, given by a permutation
of an explicit list. Slopes and second derivatives are Mathlib's `deriv`. The degree is `2k`.
-/

namespace OAMD.HunterAudit
noncomputable section

/-- Complete homogeneous symmetric polynomials of a list. -/
def h : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | z::x, n+1 => z * h (z::x) n + h x (n+1)

example (x y : ℝ) : h [x,y] 2 = x^2 + x*y + y^2 := by
  norm_num [h]; ring

theorem h_zero (x : List ℝ) : h x 0 = 1 := by cases x <;> rw [h]

theorem h_eq (x : List ℝ) (n : ℕ) : h x n = Hunter.hom x n := by
  induction x generalizing n with
  | nil => cases n <;> simp [h,Hunter.hom]
  | cons z x ih =>
    induction n with
    | zero => exact (h_zero (z::x)).trans (Hunter.start (z::x)).symm
    | succ n prev =>
      rw [h,prev,ih]
      rfl

/-- `x + t v`, entry by entry. -/
def move (x v : List ℝ) (t : ℝ) : List ℝ := List.zipWith (fun a b => a+t*b) x v

def dot (x v : List ℝ) : ℝ := (List.zipWith (· * ·) x v).sum

/-- `x` is a critical point of `h_d` on the unit sphere: unit length, and the derivative of `h_d`
vanishes along every line through `x` that is orthogonal to `x`. -/
def CriticalPoint (x : List ℝ) (d : ℕ) : Prop :=
  dot x x = 1 ∧ ∀ v : List ℝ, v.length = x.length → dot x v = 0 →
    HasDerivAt (fun t => h (move x v t) d) 0 0

/-- The slope `δ(z)`: the derivative of `t ↦ h_{2k-1}(t, x) - 2k h_{2k}(x) t`. -/
def slope (x : List ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  deriv (fun t => h (t::x) (2*k-1) - 2*k*h x (2*k)*t) z

theorem split (w : List (ℝ × ℝ)) (t : ℝ) :
    move (w.map Prod.fst) (w.map Prod.snd) t = Hunter.line w t ∧
    dot (w.map Prod.fst) (w.map Prod.snd) = Hunter.dotV w id := by
  constructor
  · unfold move Hunter.line
    induction w with
    | nil => rfl
    | cons p w ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]
  · unfold dot Hunter.dotV
    induction w with
    | nil => rfl
    | cons p w ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih,id]
      ring

theorem tally_eq (f : ℝ → ℝ) (x : List ℝ) : Hunter.tally f x = (x.map f).sum := by
  induction x with
  | nil => rfl
  | cons z x ih => simp only [Hunter.tally,ih,List.map_cons,List.sum_cons]

theorem dot_self (x : List ℝ) : dot x x = (x.map (fun z => z^2)).sum := by
  unfold dot
  induction x with
  | nil => rfl
  | cons z x ih =>
    simp only [List.zipWith_cons_cons,List.sum_cons,List.map_cons,ih]
    ring

theorem blocks_of_perm {x : List ℝ} {a b c : ℝ} {A B C : ℕ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate B b ++ List.replicate C c))) :
    Hunter.blocks x a b c A B C := by
  intro f
  rw [tally_eq,(hx.map f).sum_eq]
  simp
  ring

theorem toCrit {i A B C : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    {a b c : ℝ} (ab : a < b) (bc : b < c) {x : List ℝ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate B b ++ List.replicate C c)))
    (crit : CriticalPoint x (2*i+6)) :
    Hunter.Crit x i a b c ((2*i+6)*Hunter.hom x (2*i+6)) A B C := by
  have f := blocks_of_perm hx
  refine Hunter.critical f hA hB hC ab bc ?_ ?_
  · have u := crit.1
    rw [dot_self,← tally_eq,f] at u
    exact u
  · intro w hw ht
    have e := crit.2 (w.map Prod.snd) (by rw [← hw]; simp [Hunter.base]) (by
      rw [← hw]
      exact (split w 0).2.trans ht)
    rw [← hw] at e
    have g : (fun t => h (move (Hunter.base w) (w.map Prod.snd) t) (2*i+6)) =
        fun t => Hunter.hom (Hunter.line w t) (2*i+5+1) := by
      funext t
      rw [h_eq]
      exact congrArg (fun l => Hunter.hom l (2*i+6)) (split w t).1
    rwa [g] at e

theorem slope_eq (x : List ℝ) (i : ℕ) (z : ℝ) :
    slope x (i+3) z = Hunter.delta x (2*i+2) ((2*i+6)*Hunter.hom x (2*i+6)) z := by
  have d := (Hunter.hornerDeriv (Hunter.hom x) (2*i+2+3) z).sub
    ((hasDerivAt_id' z).const_mul ((2*i+6)*Hunter.hom x (2*i+6)))
  unfold slope
  have e : (fun t => h (t::x) (2*(i+3)-1) - 2*((i+3:ℕ):ℝ)*h x (2*(i+3))*t) =
      (fun t => Hunter.horner (Hunter.hom x) (2*i+2+3) t) -
        fun t => (2*i+6)*Hunter.hom x (2*i+6)*t := by
    funext t
    have e1 : 2*(i+3)-1 = 2*i+2+3 := by omega
    have e2 : 2*(i+3) = 2*i+6 := by ring
    rw [e1,e2,h_eq,h_eq]
    change Hunter.horner (Hunter.hom x) (2*i+2+3) t - _ = Hunter.horner (Hunter.hom x) (2*i+2+3) t - _
    push_cast
    ring
  rw [e,d.deriv,mul_one]
  rfl

/-- **Sharp residue bound in every degree `2k ≥ 6`.** The middle value may occur up to `2k-2`
times, and any number of times in degree six. -/
theorem sharp {k A B C : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (few : B ≤ 2*k-2 ∨ k = 3) {a b c : ℝ} (ab : a < b) (bc : b < c) {x : List ℝ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate B b ++ List.replicate C c)))
    (crit : CriticalPoint x (2*k)) :
    let L := 2*k*h x (2*k)
    let R := 1/slope x k a + 1/slope x k b + 1/slope x k c
    0 < L ∧ 0 < slope x k a ∧ slope x k b < 0 ∧ 0 < slope x k c ∧
    -((k:ℝ)-2)/(k-1) ≤ L*R ∧ (L*R = -((k:ℝ)-2)/(k-1) ↔ b = 0) ∧ (b = 0 → a = -c ∧ A = C) := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+3 := ⟨k-3,by omega⟩
  have e2 : 2*(i+3) = 2*i+6 := by ring
  have r := toCrit hA hB hC ab bc hx (e2 ▸ crit)
  have eL : 2*((i+3:ℕ):ℝ)*h x (2*(i+3)) = (2*i+6)*Hunter.hom x (2*i+6) := by
    rw [h_eq,e2]
    push_cast
    ring
  have q : -(((i+3:ℕ):ℝ)-2)/((i+3:ℕ)-1) = -((i:ℝ)+1)/(i+2) := by
    push_cast
    congr 1 <;> ring
  intro L R
  obtain ⟨s1,s2,s3⟩ := r.signs
  obtain ⟨t1,t2⟩ := r.sharp (by omega)
  unfold L R
  rw [slope_eq,slope_eq,slope_eq,eL,q]
  exact ⟨r.multiplier,s1,s2,s3,t1,t2,r.symmetric⟩

/-- The published pattern (ii): middle value once, unequal outer multiplicities. The bound is strict. -/
theorem prediction {k A C : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hC : 1 ≤ C) (ne : A ≠ C)
    {a b c : ℝ} (ab : a < b) (bc : b < c) {x : List ℝ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate 1 b ++ List.replicate C c)))
    (crit : CriticalPoint x (2*k)) :
    -((k:ℝ)-2)/(k-1) < 2*k*h x (2*k)*(1/slope x k a + 1/slope x k b + 1/slope x k c) := by
  obtain ⟨_,_,_,_,low,eq,sym⟩ := sharp hk hA le_rfl hC (Or.inl (by omega)) ab bc hx crit
  exact lt_of_le_of_ne low (fun e => ne (sym (eq.mp e.symm)).2)

/-- Eriksson's determinant factor is at least `k/(2(k-1))`, so it is positive. -/
theorem factor {k A C : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hC : 1 ≤ C)
    {a b c : ℝ} (ab : a < b) (bc : b < c) {x : List ℝ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate 1 b ++ List.replicate C c)))
    (crit : CriticalPoint x (2*k)) :
    let L := 2*k*h x (2*k)
    let F := 1 + A/(A+1)*(L/slope x k a) + 1/2*(L/slope x k b) + C/(C+1)*(L/slope x k c)
    0 < F ∧ (k:ℝ)/(2*(k-1)) ≤ F ∧ (F = (k:ℝ)/(2*(k-1)) ↔ b = 0 ∧ A = 1 ∧ C = 1) := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+3 := ⟨k-3,by omega⟩
  have e2 : 2*(i+3) = 2*i+6 := by ring
  have r := toCrit hA le_rfl hC ab bc hx (e2 ▸ crit)
  have eL : 2*((i+3:ℕ):ℝ)*h x (2*(i+3)) = (2*i+6)*Hunter.hom x (2*i+6) := by
    rw [h_eq,e2]
    push_cast
    ring
  have q : ((i+3:ℕ):ℝ)/(2*((i+3:ℕ)-1)) = ((i:ℝ)+3)/(2*(i+2)) := by
    push_cast
    congr 1
    ring
  obtain ⟨t1,t2⟩ := r.factor
  intro L F
  unfold F L
  rw [slope_eq,slope_eq,slope_eq,eL,q]
  exact ⟨lt_of_lt_of_le (by positivity) t1,t1,t2⟩

/-- `vᵀ (∇²h_d(x) - λ) v` with `λ = d h_d(x)`, the second derivative taken along the line `x + t v`. -/
def hessian (x v : List ℝ) (d : ℕ) : ℝ :=
  deriv (deriv (fun t => h (move x v t) d)) 0 - d*h x d*dot v v

/-- **Such points are saddles.** If the middle value occurs once, some direction `v` tangent to the
sphere at `x` has `vᵀ (∇²h_{2k}(x) - 2k h_{2k}(x)) v < 0`. -/
theorem saddle {k A C : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hC : 1 ≤ C)
    {a b c : ℝ} (ab : a < b) (bc : b < c) {x : List ℝ}
    (hx : x.Perm (List.replicate A a ++ (List.replicate 1 b ++ List.replicate C c)))
    (crit : CriticalPoint x (2*k)) :
    ∃ v : List ℝ, v.length = x.length ∧ dot x v = 0 ∧ hessian x v (2*k) < 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+3 := ⟨k-3,by omega⟩
  have e2 : 2*(i+3) = 2*i+4+2 := by ring
  rw [e2] at crit ⊢
  have r := toCrit hA le_rfl hC ab bc hx crit
  have f := blocks_of_perm hx
  have u := crit.1
  rw [dot_self,← tally_eq,f] at u
  obtain ⟨v,h1,h2⟩ := r.saddle u
  have w1 : (Hunter.spread x v).map Prod.fst = x := Hunter.spreadBase x v
  have w2 : (Hunter.spread x v).map Prod.snd = x.map v := by
    simp [Hunter.spread,Function.comp_def]
  have s := split (Hunter.spread x v)
  rw [w1,w2] at s
  refine ⟨x.map v,by simp,?_,?_⟩
  · rw [(s 0).2]
    unfold Hunter.dotV
    rw [Hunter.spreadSum,f]
    simp only [id]
    linear_combination h1
  · have e : (fun t => h (move x (x.map v) t) (2*i+4+2)) =
        fun t => Hunter.hom (Hunter.line (Hunter.spread x v) t) (2*i+4+2) := by
      funext t
      rw [h_eq,(s t).1]
    have d : dot (x.map v) (x.map v) = A*v a^2+(1:ℕ)*v b^2+C*v c^2 := by
      rw [dot_self,List.map_map,← tally_eq,f]
      rfl
    unfold hessian
    rw [e,Hunter.secondDeriv,h_eq,d]
    push_cast
    push_cast at h2
    linarith only [h2]

theorem hessianPath (a b c α β γ : ℝ) :
    hessian [a,b,c,c,c,c,c,c,c] [α,β,γ,γ,γ,γ,γ,γ,γ] 6 =
      Hunter.second (Hunter.path a b c α β γ) 4 -
        6*Hunter.hom [a,b,c,c,c,c,c,c,c] 6*(α^2+β^2+7*γ^2) := by
  have e : (fun t => h (move [a,b,c,c,c,c,c,c,c] [α,β,γ,γ,γ,γ,γ,γ,γ] t) 6) =
      fun t => Hunter.hom (Hunter.line (Hunter.path a b c α β γ) t) (4+2) := by
    funext t
    rw [h_eq]
    exact congrArg (fun l => Hunter.hom l 6) (split (Hunter.path a b c α β γ) t).1
  have d : dot [α,β,γ,γ,γ,γ,γ,γ,γ] [α,β,γ,γ,γ,γ,γ,γ,γ] = α^2+β^2+7*γ^2 := by
    rw [dot_self]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  unfold hessian
  rw [← Hunter.secondDeriv,h_eq,e,d]
  norm_cast

theorem ofStationary {x : List ℝ} {d : ℕ} (unit : dot x x = 1) (stat : Hunter.Stationary x d) :
    CriticalPoint x (d+1) := by
  refine ⟨unit,fun w hw ht => ?_⟩
  have zf : (x.zip w).map Prod.fst = x := List.map_fst_zip (by rw [hw])
  have zs : (x.zip w).map Prod.snd = w := List.map_snd_zip (by rw [hw])
  have s := split (x.zip w)
  rw [zf,zs] at s
  have g := stat (x.zip w) zf ((s 0).2.symm.trans ht)
  have e : (fun t => h (move x w t) (d+1)) = fun t => Hunter.hom (Hunter.line (x.zip w) t) (d+1) := by
    funext t
    rw [h_eq,(s t).1]
  rw [e]
  exact g

theorem tangentPart (a b c τ : ℝ) :
    List.zipWith (fun s t => s - τ*t) [1,1-(9+6-2),1,1,1,1,1,1,1] [a,b,c,c,c,c,c,c,c] =
      [1-τ*a,-12-τ*b,1-τ*c,1-τ*c,1-τ*c,1-τ*c,1-τ*c,1-τ*c,1-τ*c] := by
  have m : (1:ℝ)-(9+6-2) = -12 := by norm_num
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,m]

theorem dotVector (a b c : ℝ) :
    dot [a,b,c,c,c,c,c,c,c] [1,1-(9+6-2),1,1,1,1,1,1,1] = a-12*b+7*c := by
  simp only [dot,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  ring

section
-- stops the elaborator from unfolding the recursions; no effect on the statement
attribute [local irreducible] Hunter.hom Hunter.second

/-- **The explicit test vector fails.** Here `n = 9`, `2k = 6`, multiplicities `(1,1,7)`, and
`v = 1 - (n+2k-2) e₀ = (1,-12,1,…,1)` with `e₀` at the middle value. The form is positive at `v`
and also at the tangent component `v - ⟨x,v⟩ x`. -/
theorem vectorFails : ∃ a b c : ℝ, a < b ∧ b < c ∧
    let x := [a,b,c,c,c,c,c,c,c]
    let v : List ℝ := [1,1-(9+6-2),1,1,1,1,1,1,1]
    CriticalPoint x 6 ∧ 0 < hessian x v 6 ∧
    0 < hessian x (List.zipWith (fun s t => s - dot x v*t) v x) 6 := by
  obtain ⟨a,b,c,ab,bc,unit,stat,p1,p2⟩ := Hunter.vectorFails
  refine ⟨a,b,c,ab,bc,ofStationary (d := 5) ?_ stat,?_,?_⟩
  · rw [dot_self]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linear_combination unit
  · have m : (1:ℝ)-(9+6-2) = -12 := by norm_num
    have q : (1:ℝ)^2+(-12)^2+7*1^2 = 152 := by norm_num
    rw [m,hessianPath,q]
    exact p1
  · rw [dotVector,tangentPart,hessianPath]
    exact p2

end

/-- The hypotheses can be met above degree six: `(-r,0,r)` with `r² = 1/2`, degree eight. -/
example {r : ℝ} (sq : r^2 = 1/2) : CriticalPoint [-r,0,r] 8 := by
  refine ofStationary (d := 7) (by norm_num [dot]; linear_combination 2*sq) ?_
  refine Hunter.ofRoots (L := 4*r^6) (fun z hz => ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> norm_num [Hunter.hom,Hunter.horner] <;> ring

theorem homPerm {x y : List ℝ} (p : x.Perm y) : Hunter.hom x = Hunter.hom y := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    funext n
    change Hunter.horner (Hunter.hom _) n a = Hunter.horner (Hunter.hom _) n a
    rw [ih]
  | swap a b w => exact Hunter.swapH b a w
  | trans _ _ h1 h2 => exact h1.trans h2

/-- `(-r,0,r)` with `r² = 1/2` is a critical point in every even degree. -/
theorem symmetricPoint (m : ℕ) {r : ℝ} (sq : r^2 = 1/2) : CriticalPoint [-r,0,r] (2*m+2) := by
  have r0 : r ≠ 0 := by rintro rfl; norm_num at sq
  have odd : (-1:ℝ)^(2*m+1) = -1 := (show Odd (2*m+1) from ⟨m,rfl⟩).neg_one_pow
  have neg (z : ℝ) : Hunter.hom [-z,-r,0,r] (2*m+1) = -Hunter.hom [z,-r,0,r] (2*m+1) := by
    have h := Hunter.homNeg [z,-r,0,r] (2*m+1)
    simp only [List.map_cons,List.map_nil,neg_neg,neg_zero,odd] at h
    have p : List.Perm [-z,-r,0,r] [-z,r,0,-r] :=
      List.Perm.cons _ (List.reverse_perm [r,0,-r])
    rw [homPerm p,h]
    ring
  refine ofStationary (d := 2*m+1) (by norm_num [dot]; linear_combination 2*sq) ?_
  refine Hunter.ofRoots (L := Hunter.hom [r,-r,0,r] (2*m+1)/r) (fun z hz => ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · rw [neg r]
    field_simp
  · have h := neg 0
    rw [neg_zero] at h
    rw [mul_zero]
    linarith only [h]
  · field_simp

/-- The constant is attained in every degree `2k ≥ 6`. -/
theorem constantAttained {k : ℕ} (hk : 3 ≤ k) : ∃ r : ℝ, 0 < r ∧ CriticalPoint [-r,0,r] (2*k) ∧
    2*k*h [-r,0,r] (2*k)*(1/slope [-r,0,r] k (-r) + 1/slope [-r,0,r] k 0 + 1/slope [-r,0,r] k r) =
      -((k:ℝ)-2)/(k-1) := by
  have pos : (0:ℝ) < √(1/2) := Real.sqrt_pos.mpr (by norm_num)
  have crit : CriticalPoint [-√(1/2),0,√(1/2)] (2*k) := by
    have h := symmetricPoint (k-1) (Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num))
    rwa [show 2*(k-1)+2 = 2*k by omega] at h
  obtain ⟨_,_,_,_,_,eq,_⟩ := sharp hk le_rfl le_rfl le_rfl (Or.inl (by omega))
    (neg_lt_zero.mpr pos) pos (List.Perm.refl _) crit
  exact ⟨_,pos,crit,eq.mpr rfl⟩

#print axioms sharp
#print axioms prediction
#print axioms factor
#print axioms saddle
#print axioms vectorFails
#print axioms constantAttained

end
end OAMD.HunterAudit

