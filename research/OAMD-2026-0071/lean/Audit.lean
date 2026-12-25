import Main

/-! Independent restatement: only Mathlib notions appear in the statements below. -/

open Finset

/-- O'Neill–Verstraëte, Theorem 2, with `1` replaced by `m / ((m-1)² + 2)`, for `k ≥ t = n + 2 ≥ 3`.
`q j = σ(j)` for `j < t` and `q t = σ(1)`. A point is in the `j`-th block when it lies in every
`A h (q j)` with `φ h = j`, and for no smaller `i` in every `A h (q i)` with `φ h = i`. -/
theorem audit_bound {α : Type*} [Fintype α] [DecidableEq α] {k n m : ℕ} (hn : 1 ≤ n)
    (hm : n + 2 ≤ m) (φ : Fin k → Fin (n + 2)) (hφ : ∀ j, ∃ h, φ h = j)
    (A : Fin k → Fin m → Finset α)
    (hA : ∀ i : Fin k → Fin m, (∃ x, ∀ j, x ∈ A j (i j)) ↔ n + 2 ≤ (univ.image i).card) :
    ∑ s ∈ univ.filter (fun s : Fin (n + 1) → Fin m => ∀ a b, s a = s b → a = b),
      (let q : Fin (n + 2) → Fin m := fun j => if h : j.val < n + 1 then s ⟨j.val, h⟩ else s 0
       let D : Fin (n + 2) → Finset α := fun j => univ.filter fun x =>
         (∀ h, φ h = j → x ∈ A h (q j)) ∧ ∀ i, i < j → ¬ ∀ h, φ h = i → x ∈ A h (q i)
       (∏ j, (((D j).card.factorial : ℕ) : ℚ)) / (((∑ j, (D j).card).factorial : ℕ) : ℚ))
      ≤ (m : ℚ) / (((m : ℚ) - 1) ^ 2 + 2) := by
  refine le_trans (le_of_eq ?_) (OAMD.SetTuples.tupleSum_le hn hm φ hφ A hA)
  unfold OAMD.SetTuples.tupleSum
  refine sum_congr (filter_congr fun s _ => ⟨fun h a b e => h a b e, fun h a b e => h e⟩) fun s _ => ?_
  have hq : ∀ j : Fin (n + 2), (if h : j.val < n + 1 then s ⟨j.val, h⟩ else s 0)
      = (Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j := by
    intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [Fin.snoc_castSucc]
      have hj : j.castSucc.val < n + 1 := j.2
      simp only [hj, dite_true]
      rfl
  simp only [OAMD.SetTuples.weight, OAMD.SetTuples.invMultinomial]
  simp only [hq]
  have hD : ∀ j : Fin (n + 2),
      (univ.filter fun x => (∀ h, φ h = j → x ∈ A h ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j)) ∧
        ∀ i, i < j → ¬ ∀ h, φ h = i → x ∈ A h ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) i))
      = OAMD.SetTuples.block
        (fun j => OAMD.SetTuples.merged φ A j ((Fin.snoc s (s 0) : Fin (n + 2) → Fin m) j)) j := by
    intro j
    ext x
    simp only [OAMD.SetTuples.block, OAMD.SetTuples.merged, mem_filter, mem_univ, true_and]
  simp only [hD]

/-- The right side of `audit_bound` is at most `1/2` for `m ≥ 3`. -/
theorem audit_half (m : ℕ) (hm : 3 ≤ m) : (m : ℚ) / (((m : ℚ) - 1) ^ 2 + 2) ≤ 1 / 2 := by
  have h3 : (3 : ℚ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `t = k = m = 3`: a Bollobás (3,3)-tuple on six points for which the sum is exactly `1/2`. -/
theorem audit_example : ∃ A : Fin 3 → Fin 3 → Finset (Fin 6),
    (∀ a b c, (A 0 a ∩ A 1 b ∩ A 2 c).Nonempty ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
    ∑ a, ∑ b ∈ univ.filter (fun b => b ≠ a),
      ((((A 0 a).card.factorial * (A 1 b \ A 0 a).card.factorial *
          (A 2 a \ (A 0 a ∪ A 1 b)).card.factorial : ℕ) : ℚ) /
        (((A 0 a ∪ A 1 b ∪ A 2 a).card.factorial : ℕ) : ℚ)) = 1 / 2 :=
  ⟨OAMD.SetTuples.permsA, by decide +kernel, by decide +kernel⟩
