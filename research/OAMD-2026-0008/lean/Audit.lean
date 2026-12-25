import Main

/-!
Statements written out without the definitions of Main.lean.

For x : Fin n → ℝ the sum over i ≤ j ≤ k ≤ l of x i * x j * x k * x l is the complete
homogeneous symmetric polynomial h₄. The vector `Fin.addCases (fun _ => r) (fun _ => z)`
has r in its first u places and z in the remaining v places.
-/

open Finset

/-- The decision rule for every n ≥ 3 and all real weights a, b. -/
example (n : ℕ) (hn : 3 ≤ n) (a b : ℝ) :
    let N : ℝ := n
    let u := (n-1)/2
    let v := n-u
    let K := N*u*v/((u:ℝ)-v)^2
    let α := 6-a
    let β := 6-b
    let B := β+8/N
    let t := (6-α/N+Real.sqrt ((6-α/N)^2-2*α*β))/(2*α)
    (∀ x : Fin n → ℝ,
      a*(∑ i, (x i^2 - (∑ j, x j^2)/N)^2) + b*((∑ i, x i)^2*(∑ i, x i^2)) ≤
      24*(∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then x i*(x j*(x k*x l)) else 0)
        - (3+6/N)*(∑ i, x i^2)^2) ↔
    0 < α ∧ (16/α ≤ B ∨ 1+B/N ≥ K*((α*t-4)*(t+2/N)^3)) := by
  have h := OAMD.Quartic.originalCriterion n hn a b
  simpa only [OAMD.Quartic.works,OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.ordered4,
    OAMD.Quartic.passes,OAMD.Quartic.B0,OAMD.Quartic.base,OAMD.Quartic.arg,
    OAMD.Quartic.mult,pow_one] using h

/-- One split suffices. The group sizes u and v differ by one or by two. -/
example (u v : ℕ) (hu : 0 < u) (hv : v=u+1 ∨ v=u+2) (a b : ℝ) :
    let N : ℝ := ((u+v : ℕ) : ℝ)
    let holds := fun x : Fin (u+v) → ℝ =>
      a*(∑ i, (x i^2 - (∑ j, x j^2)/N)^2) + b*((∑ i, x i)^2*(∑ i, x i^2)) ≤
      24*(∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then x i*(x j*(x k*x l)) else 0)
        - (3+6/N)*(∑ i, x i^2)^2
    (∀ x, holds x) ↔
      ∀ r z : ℝ, holds (Fin.addCases (fun _ : Fin u => r) (fun _ : Fin v => z)) := by
  have h := (OAMD.Quartic.fixedOriginal hu hv a b).1
  simpa only [OAMD.Quartic.works,OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.ordered4,
    OAMD.Quartic.sample,pow_one] using h

/-- The worked example in dimension four, with equality at (-2, 1, 1, 1). -/
example : (∀ x : Fin 4 → ℝ,
      78/43*(∑ i, (x i^2 - (∑ j, x j^2)/4)^2) + 192/43*((∑ i, x i)^2*(∑ i, x i^2)) ≤
      24*(∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then x i*(x j*(x k*x l)) else 0)
        - (3+6/4)*(∑ i, x i^2)^2) ∧
    OAMD.Quartic.loss (78/43) (192/43) ![-2,1,1,1] = 0 := by
  constructor
  · intro x
    have h := OAMD.Quartic.four.1 x
    simpa only [OAMD.Quartic.works,OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.ordered4,
      pow_one,Nat.cast_ofNat] using h
  · rw [OAMD.Quartic.lossPower _ (by norm_num)]
    norm_num [OAMD.Quartic.p,Fin.sum_univ_succ]

/-- The same weights fail in dimension five at (-4, -4, 3, 3, 3), by exactly 1647/43. -/
example : OAMD.Quartic.loss (78/43) (192/43) ![-4,-4,3,3,3] = -1647/43 := by
  rw [OAMD.Quartic.lossPower _ (by norm_num)]
  norm_num [OAMD.Quartic.p,Fin.sum_univ_succ]

/-- The meaning of `loss`: the inequality holds at x exactly when this is not negative. -/
example (n : ℕ) (x : Fin n → ℝ) (a b : ℝ) :
    OAMD.Quartic.loss a b x =
      24*(∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then x i*(x j*(x k*x l)) else 0)
        - (3+6/(n:ℝ))*(∑ i, x i^2)^2
        - (a*(∑ i, (x i^2 - (∑ j, x j^2)/n)^2) + b*((∑ i, x i)^2*(∑ i, x i^2))) := by
  simp only [OAMD.Quartic.loss,OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.ordered4,pow_one]

/-- Sharp weights for every t > 0, with equality at one explicit vector where both
defects are positive. -/
example (u v : ℕ) (hu : 0 < u) (hv : v=u+1 ∨ v=u+2) (t : ℝ) (ht : 0 < t) :
    let N : ℝ := ((u+v : ℕ) : ℝ)
    let K := N*u*v/((u:ℝ)-v)^2
    let L := 2*t*(t+1/N)/N + K*t*(t+2/N)^3
    let α := 4/t+(1+4*t/N)/L
    let β := 12*t-2*α*t/N-2*α*t^2
    let r := (1+(v:ℝ)*t)/((u:ℝ)-v)
    let x : Fin (u+v) → ℝ := Fin.addCases (fun _ : Fin u => r) (fun _ : Fin v => -t-r)
    (∀ y : Fin (u+v) → ℝ, OAMD.Quartic.works (6-α) (6-β) y) ∧
      OAMD.Quartic.loss (6-α) (6-β) x = 0 ∧
      0 < ∑ i, (x i^2 - (∑ j, x j^2)/N)^2 ∧ 0 < (∑ i, x i)^2*(∑ i, x i^2) := by
  have h := OAMD.Quartic.tightWeights hu hv ht
  simp only [OAMD.Quartic.alpha,OAMD.Quartic.beta,OAMD.Quartic.denom,OAMD.Quartic.mult,
    OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.sample,pow_one,sub_sub_cancel] at h ⊢
  exact h

/-- Equality with both defects positive: neither weight can be increased while the other is kept. -/
example {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) (he : OAMD.Quartic.loss a b x = 0)
    (hd : 0 < OAMD.Quartic.D x) (ha : 0 < OAMD.Quartic.p x 1^2*OAMD.Quartic.p x 2)
    (ε : ℝ) (hp : 0 < ε) :
    ¬ OAMD.Quartic.works (a+ε) b x ∧ ¬ OAMD.Quartic.works a (b+ε) x := by
  unfold OAMD.Quartic.loss at he
  unfold OAMD.Quartic.works
  constructor <;> intro hc
  · linarith only [he,hc,mul_pos hp hd]
  · linarith only [he,hc,mul_pos hp ha]

/-- Step 7: the weights for which the inequality holds for every n ≥ 1 at the same time. -/
example (a b : ℝ) :
    (∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ,
      a*(∑ i, (x i^2 - (∑ j, x j^2)/(n:ℝ))^2) + b*((∑ i, x i)^2*(∑ i, x i^2)) ≤
      24*(∑ i, ∑ j, ∑ k, ∑ l, if i ≤ j ∧ j ≤ k ∧ k ≤ l then x i*(x j*(x k*x l)) else 0)
        - (3+6/(n:ℝ))*(∑ i, x i^2)^2) ↔
    0 < 6-a ∧ 0 < 6-b ∧ 16 ≤ (6-a)*(6-b) := by
  have h := OAMD.Quartic.allWeights a b
  simpa only [OAMD.Quartic.works,OAMD.Quartic.D,OAMD.Quartic.p,OAMD.Quartic.ordered4,
    OAMD.Quartic.region,pow_one] using h

#print axioms OAMD.Quartic.fixedOriginal
#print axioms OAMD.Quartic.originalCriterion
#print axioms OAMD.Quartic.tightWeights
#print axioms OAMD.Quartic.four
#print axioms OAMD.Quartic.five
#print axioms OAMD.Quartic.allWeights
