import Main

/-! The main statements written out from scratch. Nothing here uses a definition
from the proof file. `B i` stands for the matrix `P i` minus the identity, read as
a bilinear form, so `I ≤ P i ≤ 2I` says that `B i` and `I - B i` are both
positive semidefinite. Modes are numbered from 0 to n-1. -/

namespace Independent
noncomputable section
variable {n d : ℕ}

def ip (x y : Fin d → ℝ) := ∑ j, x j*y j

/-- Positive semidefinite, tested on every combination of two vectors. -/
def psd (b : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :=
  ∀ x y r t, 0 ≤ r^2*b x x + 2*r*t*b x y + t^2*b y y

/-- The squared rates supported by some admissible family of n maps on R^d. -/
def supported (n d : ℕ) : Set ℝ :=
  { r | 0 ≤ r ∧
    ∃ (F : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
      (B : Fin n → (Fin d → ℝ) → (Fin d → ℝ) → ℝ),
      ((∀ i x y (s : ℝ) k, F i (fun j => s*x j+y j) k = s*F i x k+F i y k) ∧
       (∀ i, (∀ x y, B i x y = B i y x) ∧
          ∀ x y z s, B i (fun j => s*x j+y j) z = s*B i x z+B i y z) ∧
       (∀ i, psd (B i)) ∧ (∀ i, psd (fun x y => ip x y - B i x y)) ∧
       ∀ i j : Fin n, ¬ (j.val % n = (i.val+1) % n) → ∀ x,
        2*(ip (F i x) (F i x) + B j (F i x) (F i x)) ≤ ip x x+B i x x) ∧
      ∀ k : ℕ, ∃ (a : ℕ → Fin n) (x : ℕ → Fin d → ℝ),
        ip (x 0) (x 0) = 1 ∧ (∀ t, x (t+1) = F (a t) (x t)) ∧
        r^k ≤ ip (x k) (x k) }

/-- Theorem 1, the upper bound. -/
example (n d : ℕ) (hd : 0 < d) (hn : d < n) (u : ℝ) (hu : u ≤ 1)
    (half : 1/2 ≤ u^(d+1))
    (h : (d:ℝ)*(n-1)/(d*(n-1)+(n-d)) ≤ u)
    (r : ℝ) (hr : r ∈ supported n d) : r ≤ u :=
  OAMD.Gram.frameCeiling hd hn hu half h hr

/-- The construction from unit vectors with small overlaps. -/
example (n d : ℕ) (hn : 0 < n) (v : Fin n → Fin d → ℝ)
    (hv : ∀ i, ip (v i) (v i) = 1) (h r : ℝ) (hr : 0 ≤ r)
    (eq : r*(1+h) = 1)
    (hc : ∀ i j, i ≠ j → (ip (v i) (v j))^2 ≤ h) :
    r ∈ supported n d :=
  OAMD.Gram.frameSupport hn v hv h r hr eq hc

/-- Theorem 2: vectors meeting the Welch bound give the exact optimum, and it is attained. -/
example (n d : ℕ) (hd : 0 < d) (hn : d < n)
    (half : 1/2 ≤ ((d:ℝ)*(n-1)/(d*(n-1)+(n-d)))^(d+1))
    (v : Fin n → Fin d → ℝ) (hv : ∀ i, ip (v i) (v i) = 1)
    (hc : ∀ i j, i ≠ j → (ip (v i) (v j))^2 = ((n:ℝ)-d)/(d*(n-1))) :
    IsGreatest (supported n d) ((d:ℝ)*(n-1)/(d*(n-1)+(n-d))) :=
  OAMD.Gram.frameExact hd hn half v hv fun i j ne => (hc i j ne).le

/-- One more mode than coordinates, in every dimension. -/
example (d : ℕ) (hd : 0 < d) :
    sSup (supported (d+1) d) = (d:ℝ)^2/(d^2+1) := OAMD.Gram.exactRate hd

/-- Ten modes in five coordinates: upper bound and attainment. -/
example (r : ℝ) (hr : r ∈ supported 10 5) : r ≤ 9/10 :=
  OAMD.Gram.tenCeiling hr

example : (9/10:ℝ) ∈ supported 10 5 := OAMD.Gram.tenAttain

/-- Ten modes in five coordinates, with the set written out in place. -/
example : sSup (
  { r | 0 ≤ r ∧
    ∃ (F : Fin 10 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
      (B : Fin 10 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ),
      ((∀ i x y (s : ℝ) k, F i (fun j => s*x j+y j) k = s*F i x k+F i y k) ∧
       (∀ i, (∀ x y, B i x y = B i y x) ∧
          ∀ x y z s, B i (fun j => s*x j+y j) z = s*B i x z+B i y z) ∧
       (∀ i, psd (B i)) ∧ (∀ i, psd (fun x y => ip x y - B i x y)) ∧
       ∀ i j : Fin 10, ¬ (j.val % 10 = (i.val+1) % 10) → ∀ x,
        2*(ip (F i x) (F i x) + B j (F i x) (F i x)) ≤ ip x x+B i x x) ∧
      ∀ k : ℕ, ∃ (a : ℕ → Fin 10) (x : ℕ → Fin 5 → ℝ),
        ip (x 0) (x 0) = 1 ∧ (∀ t, x (t+1) = F (a t) (x t)) ∧
        r^k ≤ ip (x k) (x k) } : Set ℝ) = 9/10 := OAMD.Gram.tenExact

/-- With ten modes, a squared rate above 9/10 needs at least six coordinates. -/
example (d : ℕ) (hd : 0 < d) (r : ℝ) (h : r ∈ supported 10 d)
    (goal : 9/10 < r) : 6 ≤ d := by
  by_contra! low
  have h1 : 1 ≤ d := hd
  have h5 : d ≤ 5 := by omega
  have half : 1/2 ≤ (9/10:ℝ)^(d+1) := by
    apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show d+1 ≤ 6 by omega))
    norm_num
  have rate : (d:ℝ)*(10-1)/(d*(10-1)+(10-d)) ≤ 9/10 := by
    have bound : (d:ℝ) ≤ 5 := by exact_mod_cast h5
    have pos : (1:ℝ) ≤ d := by exact_mod_cast h1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact goal.not_ge (OAMD.Gram.frameCeiling (n := 10) hd (show d < 10 by omega) (by norm_num) half rate h)

end
end Independent

#print axioms OAMD.Gram.frameCeiling
#print axioms OAMD.Gram.frameSupport
#print axioms OAMD.Gram.frameExact
#print axioms OAMD.Gram.exactRate
#print axioms OAMD.Gram.tenCeiling
#print axioms OAMD.Gram.tenAttain
#print axioms OAMD.Gram.tenExact
