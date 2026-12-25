import Main

/-! The statements below are written out from scratch. Nothing here uses a definition from
the proof file. `B i` stands for the matrix `P i` minus the identity, read as a bilinear
form, so `I ≤ P i ≤ 2I` says that `B i` and `I - B i` are both positive semidefinite.
`D i j` says that the comparison from mode `i` to mode `j` is omitted. The hypothesis
`one` says that every mode omits at most one comparison. -/

namespace Independent
noncomputable section
variable {n d : ℕ}

def ip (x y : Fin d → ℝ) := ∑ j, x j*y j

/-- Positive semidefinite, tested on every combination of two vectors. -/
def psd (b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :=
  ∀ x y r t, 0 ≤ r^2*b x x + 2*r*t*b x y + t^2*b y y

/-- Symmetric and linear in the first argument, hence bilinear. -/
def bilinear (b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :=
  (∀ x y, b x y = b y x) ∧ ∀ x y z s, b (fun j => s*x j+y j) z = s*b x z+b y z

/-- The squared rates supported by some admissible family of maps on R^d. -/
def supported (D : Fin n → Fin n → Prop) (d : ℕ) : Set ℝ :=
  { r | 0 ≤ r ∧
    ∃ (F : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
      (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ),
      ((∀ i x y (s : ℝ) k, F i (fun j => s*x j+y j) k = s*F i x k+F i y k) ∧
       (∀ i, bilinear (B i)) ∧
       (∀ i, psd (B i)) ∧ (∀ i, psd (fun x y => ip x y - B i x y)) ∧
       ∀ i j : Fin n, ¬ D i j → ∀ x,
        2*(ip (F i x) (F i x) + B j (F i x) (F i x)) ≤ ip x x+B i x x) ∧
      ∀ k : ℕ, ∃ (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ),
        ip (x 0) (x 0) = 1 ∧ (∀ t, x (t+1) = F (a t) (x t)) ∧
        r^k ≤ ip (x k) (x k) }

/-- The predicted value: the first case that applies decides. -/
def prediction (D : Fin n → Fin n → Prop) (r : ℝ) : Prop := by
  classical
  exact if ∃ i j, D i j ∧ D j i then r = 1
    else if ∃ i j k, D i j ∧ D j k ∧ D k i then r = 4/5
    else if ∃ i j k, D i j ∧ D j k then r^3 = 81/200
    else if ∃ i j, D i j then r^2 = 1/2
    else r = 1/2

/-- The classification: the predicted value is attained and is the largest one. -/
theorem main (hn : 2 ≤ n) (D : Fin n → Fin n → Prop)
    (one : ∀ i j k, D i j → D i k → j = k) :
    ∃ r ∈ supported D 2, prediction D r ∧ ∀ s ∈ supported D 2, s ≤ r :=
  OAMD.Realize.classification hn D one

/-! The five cases separately, without `prediction`. -/

example (hn : 2 ≤ n) (D : Fin n → Fin n → Prop) (one : ∀ i j k, D i j → D i k → j = k)
    (h : ∃ i j, D i j ∧ D j i) : IsGreatest (supported D 2) 1 := by
  obtain ⟨r,hr,p,top⟩ := main hn D one
  have e : r = 1 := by simpa [prediction,h] using p
  exact e ▸ ⟨hr,top⟩

example (hn : 2 ≤ n) (D : Fin n → Fin n → Prop) (one : ∀ i j k, D i j → D i k → j = k)
    (h2 : ¬ ∃ i j, D i j ∧ D j i) (h : ∃ i j k, D i j ∧ D j k ∧ D k i) :
    IsGreatest (supported D 2) (4/5) := by
  obtain ⟨r,hr,p,top⟩ := main hn D one
  unfold prediction at p
  rw [ite_eq_right h2,ite_eq_left h] at p
  exact p ▸ ⟨hr,top⟩

example (hn : 2 ≤ n) (D : Fin n → Fin n → Prop) (one : ∀ i j k, D i j → D i k → j = k)
    (h2 : ¬ ∃ i j, D i j ∧ D j i) (h3 : ¬ ∃ i j k, D i j ∧ D j k ∧ D k i)
    (h : ∃ i j k, D i j ∧ D j k) :
    ∃ r, 0 ≤ r ∧ r^3 = 81/200 ∧ IsGreatest (supported D 2) r := by
  obtain ⟨r,hr,p,top⟩ := main hn D one
  unfold prediction at p
  rw [ite_eq_right h2,ite_eq_right h3,ite_eq_left h] at p
  exact ⟨r,hr.1,p,hr,top⟩

example (hn : 2 ≤ n) (D : Fin n → Fin n → Prop) (one : ∀ i j k, D i j → D i k → j = k)
    (h2 : ¬ ∃ i j, D i j ∧ D j i) (path : ¬ ∃ i j k, D i j ∧ D j k) (h : ∃ i j, D i j) :
    ∃ r, 0 ≤ r ∧ r^2 = 1/2 ∧ IsGreatest (supported D 2) r := by
  obtain ⟨r,hr,p,top⟩ := main hn D one
  unfold prediction at p
  rw [ite_eq_right h2,ite_eq_right (fun ⟨i,j,k,a,b,_⟩ => path ⟨i,j,k,a,b⟩),
    ite_eq_right path,ite_eq_left h] at p
  exact ⟨r,hr.1,p,hr,top⟩

example (hn : 2 ≤ n) : IsGreatest (supported (fun _ _ : Fin n => False) 2) (1/2) := by
  obtain ⟨r,hr,p,top⟩ := main hn (fun _ _ : Fin n => False) (fun _ _ _ h => h.elim)
  have e : r = 1/2 := by simpa [prediction] using p
  exact e ▸ ⟨hr,top⟩

/-- Smallest instance of the third case: three modes, omitted comparisons 0 → 1 and 1 → 2. -/
example : ∃ r, 0 ≤ r ∧ r^3 = 81/200 ∧ IsGreatest
    (supported (fun i j : Fin 3 => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) 2) r := by
  obtain ⟨r,hr,p,top⟩ := main (by norm_num)
    (fun i j : Fin 3 => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) (by decide)
  unfold prediction at p
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide)] at p
  exact ⟨r,hr.1,p,hr,top⟩

/-- Omitted comparisons that form one cycle through all modes. -/
example (hn : 2 ≤ n) : ∃ r, 0 ≤ r ∧
    (if n = 2 then r = 1 else if n = 3 then r = 4/5 else r^3 = 81/200) ∧
    IsGreatest (supported (fun i j : Fin n => j.val = (i.val+1) % n) 2) r := by
  obtain ⟨r,hr,p,top⟩ := OAMD.Realize.cyclic hn
  exact ⟨r,hr.1,p,hr,top⟩

/-- Finite-time bound along any trajectory, with a constant that does not depend on `n`. -/
example (hn : 2 ≤ n) (D : Fin n → Fin n → Prop) (one : ∀ i j k, D i j → D i k → j = k)
    (r : ℝ) (hr : 0 ≤ r) (value : prediction D r)
    (B : Fin n → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (sym : ∀ i, bilinear (B i))
    (pos : ∀ i, psd (B i)) (cap : ∀ i, psd (fun x y => ip x y - B i x y))
    (a : ℕ → Fin n) (x : ℕ → Fin 2 → ℝ) (init : ip (x 0) (x 0) = 1)
    (step : ∀ t j, ¬D (a t) j →
      2*(ip (x (t+1)) (x (t+1))+B j (x (t+1)) (x (t+1))) ≤
        ip (x t) (x t)+B (a t) (x t) (x t)) (k : ℕ) :
    ip (x (k+1)) (x (k+1))*r^3 ≤ r^k :=
  OAMD.Realize.finite hn D one r hr value B sym pos cap a x init step k

end
end Independent

#print axioms OAMD.Realize.classification
#print axioms OAMD.Realize.finite
#print axioms OAMD.Realize.cyclic
#print axioms OAMD.Asymmetry.byHand
