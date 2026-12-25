import Main

/-! Independent restatement. The statements below use only Mathlib notions and the definitions in this file. -/

/-- Where the facility goes for threshold `T` when the selected agent reports `z`. -/
noncomputable def place (T z : ℝ) : ℝ := if z ≤ T then min 1 (2*T) else max 0 (2*T-1)

/-- Expected distance to the facility for an agent at `p`, if the reports are `r 1, ..., r n`.
The selected agent `j` is uniform. With probability `l` the threshold is uniform on `[0,1]`, otherwise it is `1/2`. -/
noncomputable def expDist (l : ℝ) (n : ℕ) (p : ℝ) (r : Fin n → ℝ) : ℝ :=
  (1/(n:ℝ)) * ∑ j, (l * (∫ T in (0:ℝ)..1, |p - place T (r j)|) + (1-l) * |p - place (1/2) (r j)|)

/-- Expected sum of the distances when everybody tells the truth. -/
noncomputable def welfare (l : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, expDist l n (x i) x

theorem welfare_eq (l : ℝ) (n : ℕ) (x : Fin n → ℝ) : welfare l n x = OAMD.Obnoxious.SU l x := by
  unfold welfare expDist OAMD.Obnoxious.SU
  rw [← Finset.mul_sum, Finset.sum_comm]; rfl

/-- No agent gains by a false report. -/
theorem audit_strategyproof (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    expDist l n (x i) (Function.update x i r) ≤ expDist l n (x i) x :=
  OAMD.Obnoxious.strategyproof l l0 l1 n x hx i r hr hr'

/-- The same for every fixed threshold and the selected agent. -/
theorem audit_threshold (T : ℝ) (h0 : 0 ≤ T) (h1 : T ≤ 1) (x r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |x - place T r| ≤ |x - place T x| :=
  OAMD.Obnoxious.out_sp T h0 h1 x r hx hx'

/-- `λ = 21/25`: the best sum of distances is at most `10000/6989` times the expected one. -/
theorem audit_21_25 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : ∑ i, |x i - y| ≤ 10000/6989 * welfare (21/25) n x := by
  have := OAMD.Obnoxious.ratio_21_25 n hn x hx y hy hy'
  rw [welfare_eq]; linarith

/-- `λ = 93/100`: the best sum of distances is at most `10000/6967` times the expected one. -/
theorem audit_93_100 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : ∑ i, |x i - y| ≤ 10000/6967 * welfare (93/100) n x := by
  have := OAMD.Obnoxious.ratio_93_100 n hn x hx y hy hy'
  rw [welfare_eq]; linarith

/-- One profile of seven agents: for every `λ` the facility at `0` is better by a factor of at least `1.4303`. -/
theorem audit_floor : ∃ x : Fin 7 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ l : ℝ, 0 ≤ l → l ≤ 1 → 0 < welfare l 7 x ∧ 1.4303 * welfare l 7 x ≤ ∑ i, |x i - 0| := by
  refine ⟨OAMD.Obnoxious.bad, OAMD.Obnoxious.bad_mem, fun l l0 l1 => ?_⟩
  rw [welfare_eq]
  refine ⟨OAMD.Obnoxious.bad_pos l l0 l1, ?_⟩
  have := OAMD.Obnoxious.family_floor l l0 l1
  norm_num at this ⊢; linarith

#print axioms audit_strategyproof
#print axioms audit_threshold
#print axioms audit_21_25
#print axioms audit_93_100
#print axioms audit_floor
