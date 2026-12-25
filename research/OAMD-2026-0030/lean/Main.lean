import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The accuracy factor of path-dependent quadratic Lyapunov functions is attained

Ahmadi, Jungers, Parrilo and Roozbehani (arXiv:1111.3427v2, Theorems 5.4 and 6.1) prove that the
estimate of the joint spectral radius from path-dependent quadratic Lyapunov functions of path
length `M` is at most `n ^ (1 / (2 (M + 1)))` times the true value, and ask (p. 20, for `M = 1`)
whether it is tight. Here: for `n ≥ 1` one finite set of `n × n` matrices attains it for every `M`.
The case `M = 0` is due to Gurvits and Samorodnitsky (CDC-ECC 2005, Proposition 1.7), who use the
same matrices without the identity.
-/

open Matrix Filter Topology

namespace OAMD.PathTight

variable {n : ℕ} {ι : Type}

/-- Operator norm induced by the sup norm on `ℝⁿ` (largest absolute row sum). -/
noncomputable def nrm (B : Matrix (Fin n) (Fin n) ℝ) : ℝ := ⨆ i, ∑ j, |B i j|

/-- `ρ` is the joint spectral radius of the family `A`: the limit of the `k`-th root of the largest
norm of a product of length `k`. -/
def IsJSR (A : ι → Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Prop :=
  Tendsto (fun k : ℕ => (⨆ w : Fin k → ι, nrm (List.ofFn fun i => A (w i)).prod) ^ (1 / (k : ℝ)))
    atTop (𝓝 ρ)

/-- The linear matrix inequalities (6.2) of arXiv:1111.3427v2 for the matrices `A / r`, with
`l = M + 1`: one positive definite form for each word of length `M`, and
`A_jᵀ P_{i₁…i_M} A_j ⪯ r² P_{i₂…i_M j}`. For `M = 0` there is a single form (`common_iff`), and for
`M = 1` these are the inequalities (5.1) (`cert_one_iff`). -/
def Cert (A : ι → Matrix (Fin n) (Fin n) ℝ) (M : ℕ) (r : ℝ) : Prop :=
  ∃ P : (Fin M → ι) → Matrix (Fin n) (Fin n) ℝ, (∀ w, (P w).PosDef) ∧
    ∀ e : Fin (M + 1) → ι,
      (r ^ 2 • P (Fin.tail e) -
        (A (e (Fin.last M)))ᵀ * P (Fin.init e) * A (e (Fin.last M))).PosSemidef

/-- Path length zero is one common quadratic Lyapunov function. -/
theorem common_iff (A : ι → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Cert A 0 r ↔ ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧
      ∀ i, (r ^ 2 • Q - (A i)ᵀ * Q * A i).PosSemidef := by
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨P Fin.elim0, hP _, fun i => ?_⟩
    have := h fun _ => i
    rwa [Subsingleton.elim (Fin.tail _) (Fin.elim0 : Fin 0 → ι),
      Subsingleton.elim (Fin.init _) (Fin.elim0 : Fin 0 → ι)] at this
  · rintro ⟨Q, hQ, h⟩
    exact ⟨fun _ => Q, fun _ => hQ, fun e => h _⟩

/-- Path length one, written as (5.1) in the source: `A_iᵀ P_j A_i ⪯ r² P_i` for all `i, j`. -/
theorem cert_one_iff (A : ι → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Cert A 1 r ↔ ∃ P : ι → Matrix (Fin n) (Fin n) ℝ, (∀ i, (P i).PosDef) ∧
      ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef := by
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨fun i => P fun _ => i, fun _ => hP _, fun i j => ?_⟩
    have := h ![j, i]
    have a1 : (Fin.tail (![j, i] : Fin 2 → ι)) = fun _ => i := by
      funext t; fin_cases t; rfl
    have a2 : (Fin.init (![j, i] : Fin 2 → ι)) = fun _ => j := by
      funext t; fin_cases t; rfl
    rw [a1, a2] at this
    exact this
  · rintro ⟨P, hP, h⟩
    exact ⟨fun w => P (w 0), fun _ => hP _, fun e => h (e 1) (e 0)⟩

/-- The quadratic form of `P`. -/
def qf (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

lemma edge {P Q B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (h : (r ^ 2 • Q - Bᵀ * P * B).PosSemidef) (x : Fin n → ℝ) :
    qf P (B *ᵥ x) ≤ r ^ 2 * qf Q x := by
  have h1 := h.dotProduct_mulVec_nonneg x
  have h2 : x ⬝ᵥ ((Bᵀ * P * B) *ᵥ x) = qf P (B *ᵥ x) := by
    rw [qf, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h2, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  unfold qf at *
  linarith

/-! ### Lower bound: the closed walk `j, 1, …, 1` -/

/-- The word with the letter `j` in place `M` and the identity elsewhere. -/
def seq (o j : ι) (M t : ℕ) : ι := if t = M then j else o

lemma walk {A : ι → Matrix (Fin n) (Fin n) ℝ} {M : ℕ} {r : ℝ} {o : ι} (ho : A o = 1)
    {P : (Fin M → ι) → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ e : Fin (M + 1) → ι,
      (r ^ 2 • P (Fin.tail e) -
        (A (e (Fin.last M)))ᵀ * P (Fin.init e) * A (e (Fin.last M))).PosSemidef)
    (j : ι) (x : Fin n → ℝ) :
    qf (P fun _ => o) (A j *ᵥ x) ≤ (r ^ 2) ^ (M + 1) * qf (P fun _ => o) x := by
  -- nodes of the walk
  let N : ℕ → (Fin M → ι) := fun k t => seq o j M (k + t)
  have step : ∀ k, qf (P (N k)) (A (seq o j M (k + M)) *ᵥ x) ≤ r ^ 2 * qf (P (N (k + 1))) x := by
    intro k
    have h := edge (hP fun t => seq o j M (k + t)) x
    have h1 : (Fin.tail fun t : Fin (M + 1) => seq o j M (k + t)) = N (k + 1) := by
      funext t; simp only [Fin.tail, N, Fin.val_succ]; congr 1; omega
    have h2 : (Fin.init fun t : Fin (M + 1) => seq o j M (k + t)) = N k := by
      funext t; simp only [Fin.init, N, Fin.val_castSucc]
    rw [h1, h2] at h
    simpa using h
  have h0 : N 0 = fun _ => o := by
    funext t; have := t.2; simp only [N, seq]; rw [ite_eq_right (by omega)]
  have hM : N (M + 1) = fun _ => o := by
    funext t; simp only [N, seq]; rw [ite_eq_right (by omega)]
  have rest : ∀ k, qf (P (N 1)) x ≤ (r ^ 2) ^ k * qf (P (N (k + 1))) x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (k + 1)
      have h3 : seq o j M (k + 1 + M) = o := by simp only [seq]; rw [ite_eq_right (by omega)]
      rw [h3, ho, Matrix.one_mulVec] at h
      calc _ ≤ _ := ih
        _ ≤ (r ^ 2) ^ k * (r ^ 2 * qf (P (N (k + 1 + 1))) x) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
  have h := step 0
  have h4 : seq o j M (0 + M) = j := by simp [seq]
  rw [h4, h0] at h
  have h5 := rest M
  rw [hM] at h5
  calc _ ≤ _ := h
    _ ≤ r ^ 2 * ((r ^ 2) ^ M * qf (P fun _ => o) x) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- All absolute row sums are at most one: `B` maps the cube into itself. -/
def Row (B : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i, ∑ j, |B i j| ≤ 1

/-- Data of a worst-case family: the identity `o`, and matrices `a b` that send the basis vector
`k b` to `h b`, where the `h b` are balanced (`∑ h hᵀ = n c I`) and every `k` occurs `c` times. -/
structure Worst (A : ι → Matrix (Fin n) (Fin n) ℝ) : Prop where
  o : ∃ o, A o = 1
  row_le : ∀ i, Row (A i)
  data : ∃ (β : Type) (_ : Fintype β) (a : β → ι) (h : β → Fin n → ℝ) (k : β → Fin n) (c : ℝ),
    0 < c ∧ (∀ b, A (a b) *ᵥ Pi.single (k b) 1 = h b) ∧
    (∀ i j, ∑ b, h b i * h b j = if i = j then n * c else 0) ∧
    ∀ i, ∑ b, (if k b = i then (1 : ℝ) else 0) = c

lemma qf_single (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : qf P (Pi.single i 1) = P i i := by
  simp [qf]

/-- A positive definite `Q` with `Q(A_i x) ≤ R Q(x)` for all `i, x` forces `R ≥ n`. -/
lemma lower_core (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) {R : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (hw : ∀ i x, qf Q (A i *ᵥ x) ≤ R * qf Q x) : (n : ℝ) ≤ R := by
  obtain ⟨β, _, a, h, k, c, hc, hh, hbal, hk⟩ := hA.data
  have hdiag : ∀ i, 0 < Q i i := fun i => hQ.diag_pos
  have htr : 0 < ∑ i, Q i i :=
    Finset.sum_pos (fun i _ => hdiag i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : ∀ b, qf Q (h b) ≤ R * Q (k b) (k b) := by
    intro b
    have := hw (a b) (Pi.single (k b) 1)
    rwa [hh, qf_single] at this
  have h2 : ∑ b, qf Q (h b) = n * c * ∑ i, Q i i := by
    calc ∑ b, qf Q (h b) = ∑ b, ∑ i, ∑ j, Q i j * (h b i * h b j) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [qf, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, Q i j * ∑ b, h b i * h b j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = _ := by
          simp only [hbal, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ b, Q (k b) (k b) = c * ∑ i, Q i i := by
    calc ∑ b, Q (k b) (k b) = ∑ b, ∑ i, (if k b = i then (1 : ℝ) else 0) * Q i i := by
          refine Finset.sum_congr rfl fun b _ => by simp
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hk]
  have h4 : ∑ b, qf Q (h b) ≤ R * ∑ b, Q (k b) (k b) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => h1 b
  rw [h2, h3] at h4
  have h5 : (n : ℝ) * (c * ∑ i, Q i i) ≤ R * (c * ∑ i, Q i i) := by linarith
  exact le_of_mul_le_mul_right h5 (mul_pos hc htr)

lemma lower (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) {M : ℕ} {r : ℝ}
    (hr : Cert A M r) : (n : ℝ) ≤ (r ^ 2) ^ (M + 1) := by
  obtain ⟨P, hpos, hP⟩ := hr
  obtain ⟨o, ho⟩ := hA.o
  exact lower_core hn hA (hpos _) (walk ho hP)

/-! ### Adding the identity, and the dual graph -/

/-- **Transfer.** If the identity is among the matrices, a path-dependent certificate of path
length `M` and rate `r` contains a common quadratic certificate of rate `r ^ (M + 1)`. -/
theorem transfer {A : ι → Matrix (Fin n) (Fin n) ℝ} {o : ι} (ho : A o = 1) {M : ℕ} {r : ℝ}
    (hr : Cert A M r) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧
      ∀ i, ((r ^ (M + 1)) ^ 2 • Q - (A i)ᵀ * Q * A i).PosSemidef := by
  obtain ⟨P, hpos, hP⟩ := hr
  refine ⟨P fun _ => o, hpos _, fun i => PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_⟩
  · have h : (P fun _ => o)ᵀ = P fun _ => o := by
      have := (hpos fun _ => o).isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, h,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · have h := walk ho hP i x
    have h2 : x ⬝ᵥ (((A i)ᵀ * (P fun _ => o) * A i) *ᵥ x) = qf (P fun _ => o) (A i *ᵥ x) := by
      rw [qf, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h2, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← pow_mul, mul_comm (M + 1) 2, pow_mul]
    unfold qf at *
    linarith

/-- The inequalities of the dual graph (the De Bruijn graph itself; (5.2) when `M = 1`):
`A_jᵀ P_{i₂…i_M j} A_j ⪯ r² P_{i₁…i_M}`. -/
def CertDual (A : ι → Matrix (Fin n) (Fin n) ℝ) (M : ℕ) (r : ℝ) : Prop :=
  ∃ P : (Fin M → ι) → Matrix (Fin n) (Fin n) ℝ, (∀ w, (P w).PosDef) ∧
    ∀ e : Fin (M + 1) → ι,
      (r ^ 2 • P (Fin.init e) -
        (A (e (Fin.last M)))ᵀ * P (Fin.tail e) * A (e (Fin.last M))).PosSemidef

lemma walk_dual {A : ι → Matrix (Fin n) (Fin n) ℝ} {M : ℕ} {r : ℝ} {o : ι} (ho : A o = 1)
    {P : (Fin M → ι) → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ e : Fin (M + 1) → ι,
      (r ^ 2 • P (Fin.init e) -
        (A (e (Fin.last M)))ᵀ * P (Fin.tail e) * A (e (Fin.last M))).PosSemidef)
    (j : ι) (x : Fin n → ℝ) :
    qf (P fun _ => o) (A j *ᵥ x) ≤ (r ^ 2) ^ (M + 1) * qf (P fun _ => o) x := by
  let N : ℕ → (Fin M → ι) := fun k t => seq o j M (k + t)
  have step : ∀ k y, qf (P (N (k + 1))) (A (seq o j M (k + M)) *ᵥ y) ≤ r ^ 2 * qf (P (N k)) y := by
    intro k y
    have h := edge (hP fun t => seq o j M (k + t)) y
    have h1 : (Fin.tail fun t : Fin (M + 1) => seq o j M (k + t)) = N (k + 1) := by
      funext t; simp only [Fin.tail, N, Fin.val_succ]; congr 1; omega
    have h2 : (Fin.init fun t : Fin (M + 1) => seq o j M (k + t)) = N k := by
      funext t; simp only [Fin.init, N, Fin.val_castSucc]
    rw [h1, h2] at h
    simpa using h
  have h0 : N 0 = fun _ => o := by
    funext t; have := t.2; simp only [N, seq]; rw [ite_eq_right (by omega)]
  have hM : N (M + 1) = fun _ => o := by
    funext t; simp only [N, seq]; rw [ite_eq_right (by omega)]
  have rest : ∀ k y, qf (P (N (k + 1))) y ≤ (r ^ 2) ^ k * qf (P (N 1)) y := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (k + 1) y
      have h3 : seq o j M (k + 1 + M) = o := by simp only [seq]; rw [ite_eq_right (by omega)]
      rw [h3, ho, Matrix.one_mulVec] at h
      calc _ ≤ _ := h
        _ ≤ r ^ 2 * ((r ^ 2) ^ k * qf (P (N 1)) y) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  have h := step 0 x
  have h4 : seq o j M (0 + M) = j := by simp [seq]
  rw [h4, h0] at h
  have h5 := rest M (A j *ᵥ x)
  rw [hM] at h5
  calc _ ≤ _ := h5
    _ ≤ (r ^ 2) ^ M * (r ^ 2 * qf (P fun _ => o) x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma lower_dual (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) {M : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr : CertDual A M r) : (n : ℝ) ^ (1 / (2 * (M + 1) : ℝ)) ≤ r := by
  obtain ⟨P, hpos, hP⟩ := hr
  obtain ⟨o, ho⟩ := hA.o
  have h := lower_core hn hA (hpos _) (walk_dual ho hP)
  have hM : (0 : ℝ) < 2 * (M + 1) := by positivity
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hr0.le hM]
  refine h.trans (le_of_eq ?_)
  rw [← pow_mul, ← Real.rpow_natCast]
  push_cast; rfl

/-! ### The cube is invariant, so the joint spectral radius is one -/

lemma row_one : Row (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i; simp [Matrix.one_apply, apply_ite abs]

lemma Row.mul {B C : Matrix (Fin n) (Fin n) ℝ} (hB : Row B) (hC : Row C) : Row (B * C) := by
  intro i
  calc ∑ k, |(B * C) i k| ≤ ∑ k, ∑ j, |B i j| * |C j k| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ = ∑ j, |B i j| * ∑ k, |C j k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ ≤ ∑ j, |B i j| * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)
    _ ≤ 1 := by simpa using hB i

lemma row_list {l : List (Matrix (Fin n) (Fin n) ℝ)} (h : ∀ B ∈ l, Row B) : Row l.prod := by
  induction l with
  | nil => simpa using row_one
  | cons B l ih =>
    rw [List.prod_cons]
    exact (h B (by simp)).mul (ih fun C hC => h C (by simp [hC]))

lemma nrm_one (hn : 0 < n) : nrm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : ∀ i : Fin n, ∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| = 1 := by
    intro i; simp [Matrix.one_apply, apply_ite abs]
  simp [nrm, this]

/-- If the cube is invariant and the powers of one matrix do not shrink, the radius is one. -/
lemma jsr_of (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, Row (A i)) (o : ι)
    (ho : ∀ k : ℕ, 1 ≤ nrm (A o ^ k)) : IsJSR A 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty ι := ⟨o⟩
  have hle : ∀ (k : ℕ) (w : Fin k → ι), nrm (List.ofFn fun i => A (w i)).prod ≤ 1 := by
    intro k w
    refine ciSup_le fun i => row_list ?_ i
    intro B hB
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hB
    exact hA _
  have key : ∀ k : ℕ, (⨆ w : Fin k → ι, nrm (List.ofFn fun i => A (w i)).prod) = 1 := by
    intro k
    refine le_antisymm (ciSup_le (hle k)) ?_
    have h1 : 1 ≤ nrm (List.ofFn fun i : Fin k => A ((fun _ => o) i)).prod := by
      simpa [List.ofFn_const] using ho k
    exact h1.trans (le_ciSup (f := fun w : Fin k → ι => nrm (List.ofFn fun i => A (w i)).prod)
      ⟨1, by rintro _ ⟨w, rfl⟩; exact hle k w⟩ fun _ => o)
  unfold IsJSR
  simp only [key, Real.one_rpow]
  exact tendsto_const_nhds

lemma jsr_one (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) : IsJSR A 1 := by
  obtain ⟨o, ho⟩ := hA.o
  exact jsr_of hn hA.row_le o fun k => by rw [ho, one_pow, nrm_one hn]

/-! ### Upper bound: the certificate of the paper, built from the Euclidean form -/

/-- Product of the letters `s 0, …, s (k-1)`, later letters on the left. -/
def G (A : ι → Matrix (Fin n) (Fin n) ℝ) (s : ℕ → ι) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => A (s k) * G A s k

lemma G_congr (A : ι → Matrix (Fin n) (Fin n) ℝ) {s t : ℕ → ι} :
    ∀ k, (∀ i < k, s i = t i) → G A s k = G A t k
  | 0, _ => rfl
  | k + 1, h => by
    rw [G, G, h k (by omega), G_congr A k fun i hi => h i (by omega)]

lemma G_shift (A : ι → Matrix (Fin n) (Fin n) ℝ) (s : ℕ → ι) :
    ∀ k, G A s (k + 1) = G A (fun t => s (t + 1)) k * A (s 0)
  | 0 => by simp [G]
  | k + 1 => by
    rw [G, G_shift A s k, G, Matrix.mul_assoc]

lemma row_G {A : ι → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i, Row (A i)) (s : ℕ → ι) :
    ∀ k, Row (G A s k)
  | 0 => row_one
  | k + 1 => (h _).mul (row_G h s k)

lemma gram_psd (B : Matrix (Fin n) (Fin n) ℝ) : (Bᵀ * B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [Matrix.mul_apply, mul_comm]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma smul_psd {B : Matrix (Fin n) (Fin n) ℝ} (h : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have := h.isHermitian
    unfold Matrix.IsHermitian at *
    rw [conjTranspose_smul, this, star_trivial]
  · rw [Matrix.smul_mulVec, dotProduct_smul]
    exact mul_nonneg hc (h.dotProduct_mulVec_nonneg x)

lemma one_posDef : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.IsHermitian]) fun x hx => ?_
  rw [star_trivial, Matrix.one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

/-- A word read backwards, padded by `o`. -/
def rw' (o : ι) {M : ℕ} (w : Fin M → ι) (t : ℕ) : ι :=
  if h : t < M then w ⟨M - 1 - t, by omega⟩ else o

lemma psd_of_row {B : Matrix (Fin n) (Fin n) ℝ} (hB : Row B) {N : ℝ} (hN : N = n) (hn : 0 < n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - N⁻¹ • (Bᵀ * B)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.one_apply, Matrix.mul_apply, eq_comm, mul_comm]
  have h1 : star x ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) - N⁻¹ • (Bᵀ * B)) *ᵥ x) =
      ∑ i, x i ^ 2 - N⁻¹ * ∑ i, (B *ᵥ x) i ^ 2 := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [h1]
  set S := ∑ i, x i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx : ∀ j, |x j| ≤ √S := fun j =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h2 : ∀ i, (B *ᵥ x) i ^ 2 ≤ S := by
    intro i
    have h3 : |(B *ᵥ x) i| ≤ √S := by
      calc |(B *ᵥ x) i| = |∑ j, B i j * x j| := rfl
        _ ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |B i j| * √S := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
        _ = (∑ j, |B i j|) * √S := by rw [Finset.sum_mul]
        _ ≤ 1 * √S := mul_le_mul_of_nonneg_right (hB i) (Real.sqrt_nonneg _)
        _ = √S := one_mul _
    calc (B *ᵥ x) i ^ 2 = |(B *ᵥ x) i| ^ 2 := (sq_abs _).symm
      _ ≤ √S ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = S := Real.sq_sqrt hS
  have h4 : ∑ i, (B *ᵥ x) i ^ 2 ≤ n * S := by
    calc _ ≤ ∑ _i : Fin n, S := Finset.sum_le_sum fun i _ => h2 i
      _ = _ := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hN, sub_nonneg, inv_mul_le_iff₀ hn']
  exact h4

lemma telescope (S : ℕ → Matrix (Fin n) (Fin n) ℝ) {q : ℝ} (hq : q ≠ 0) :
    ∀ m, q • ∑ k ∈ Finset.range m, (q⁻¹) ^ k • S k - ∑ k ∈ Finset.range m, (q⁻¹) ^ k • S (k + 1) =
      q • (S 0 - (q⁻¹) ^ m • S m)
  | 0 => by simp
  | m + 1 => by
    have ih := telescope S hq m
    rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add]
    have e : q • (q⁻¹) ^ (m + 1) • S (m + 1) = (q⁻¹) ^ m • S (m + 1) := by
      rw [smul_smul]; congr 1; rw [pow_succ]; field_simp
    rw [smul_sub, e]
    rw [smul_sub] at ih
    have : ∀ a b c d s t : Matrix (Fin n) (Fin n) ℝ, a - b = c - d →
        a + d - (b + t) = c - t := by
      intro a b c d _ t h
      have : a = c - d + b := by rw [← h]; abel
      rw [this]; abel
    exact this _ _ _ _ 0 _ ih

lemma upper (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) {M : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr : (r ^ 2) ^ (M + 1) = n) : Cert A M r := by
  obtain ⟨o, ho⟩ := hA.o
  have hq : r ^ 2 ≠ 0 := by positivity
  let P : (Fin M → ι) → Matrix (Fin n) (Fin n) ℝ := fun w =>
    ∑ k ∈ Finset.range (M + 1), ((r ^ 2)⁻¹) ^ k • ((G A (rw' o w) k)ᵀ * G A (rw' o w) k)
  refine ⟨P, fun w => ?_, fun e => ?_⟩
  · simp only [P]
    rw [Finset.sum_range_succ']
    refine PosDef.posSemidef_add (posSemidef_sum _ fun k _ => ?_) ?_
    · exact smul_psd (gram_psd _) (by positivity)
    · simpa [G] using (one_posDef (n := n))
  · let s : ℕ → ι := fun t => if h : t ≤ M then e ⟨M - t, by omega⟩ else o
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => (G A s k)ᵀ * G A s k
    have h1 : P (Fin.tail e) = ∑ k ∈ Finset.range (M + 1), ((r ^ 2)⁻¹) ^ k • S k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ M := by have := Finset.mem_range.1 hk; omega
      have : G A (rw' o (Fin.tail e)) k = G A s k := by
        refine G_congr A k fun t ht => ?_
        simp only [rw', s, Fin.tail]
        rw [dite_eq_left (by omega : t < M), dite_eq_left (by omega : t ≤ M)]
        congr 1; ext; simp; omega
      simp only [S, this]
    have h2 : (A (e (Fin.last M)))ᵀ * P (Fin.init e) * A (e (Fin.last M)) =
        ∑ k ∈ Finset.range (M + 1), ((r ^ 2)⁻¹) ^ k • S (k + 1) := by
      simp only [P]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ M := by have := Finset.mem_range.1 hk; omega
      have : G A s (k + 1) = G A (rw' o (Fin.init e)) k * A (e (Fin.last M)) := by
        rw [G_shift]
        congr 1
        · refine G_congr A k fun t ht => ?_
          simp only [rw', s, Fin.init]
          rw [dite_eq_left (by omega : t < M), dite_eq_left (by omega : t + 1 ≤ M)]
          congr 1; ext; simp; omega
      simp only [S, this, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h1, h2, telescope S hq]
    refine smul_psd ?_ (by positivity)
    have h3 : S 0 = 1 := by simp [S, G]
    rw [h3, inv_pow, hr]
    exact psd_of_row (row_G hA.row_le s (M + 1)) rfl hn

lemma attains (hn : 0 < n) {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Worst A) :
    IsJSR A 1 ∧ ∀ M : ℕ, IsLeast {r : ℝ | 0 < r ∧ Cert A M r} ((n : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) := by
  refine ⟨jsr_one hn hA, fun M => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (2 * (M + 1) : ℝ) ≠ 0 := by positivity
  have hv : (((n : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) ^ 2) ^ (M + 1) = n := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    push_cast
    rw [one_div, inv_mul_cancel₀ hM, Real.rpow_one]
  refine ⟨⟨by positivity, upper hn hA (by positivity) hv⟩, ?_⟩
  rintro r ⟨hr0, hr⟩
  have h := lower hn hA hr
  rw [← hv, ← pow_mul, ← pow_mul] at h
  exact le_of_pow_le_pow_left₀ (by positivity) hr0.le h

/-! ### Worst-case families in every dimension -/

/-- The matrix with column `k` equal to `h` and all other entries zero. -/
def col (h : Fin n → ℝ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = k then h i else 0

lemma col_single (h : Fin n → ℝ) (k : Fin n) : col h k *ᵥ Pi.single k 1 = h := by
  ext i; simp [col]

lemma row_col {h : Fin n → ℝ} (hh : ∀ i, |h i| = 1) (k : Fin n) : Row (col h k) := by
  intro i; simp [col, apply_ite abs, hh]

/-- `±1` from a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

lemma sg_sum (i j : Fin n) :
    ∑ s : Fin n → Bool, sg (s i) * sg (s j) = if i = j then (2 : ℝ) ^ n else 0 := by
  split_ifs with hij
  · subst hij
    have : ∀ s : Fin n → Bool, sg (s i) * sg (s i) = 1 := by
      intro s; cases s i <;> simp [sg]
    simp [this]
  · let f : (Fin n → Bool) → (Fin n → Bool) := fun s => Function.update s i (!s i)
    have hf : Function.Involutive f := by
      intro s; ext t
      by_cases ht : t = i
      · subst ht; simp [f]
      · simp [f, ht]
    have h1 : ∑ s, sg (f s i) * sg (f s j) = ∑ s : Fin n → Bool, sg (s i) * sg (s j) :=
      Equiv.sum_comp (hf.toPerm f) fun s : Fin n → Bool => sg (s i) * sg (s j)
    have h2 : ∀ s : Fin n → Bool,
        sg (f s i) * sg (f s j) = -(sg (s i) * sg (s j)) := by
      intro s
      simp only [f, Function.update_self, Function.update_of_ne (Ne.symm hij), sg_not]
      ring
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith

/-- The identity and all `h eₖᵀ` with `h` a sign vector. -/
def full (n : ℕ) : Option ((Fin n → Bool) × Fin n) → Matrix (Fin n) (Fin n) ℝ
  | none => 1
  | some (s, k) => col (fun i => sg (s i)) k

lemma worst_full (n : ℕ) {κ : Type} (φ : κ ≃ Option ((Fin n → Bool) × Fin n)) :
    Worst fun i => full n (φ i) where
  o := ⟨φ.symm none, by simp [full]⟩
  row_le i := by
    rcases h : φ i with _ | ⟨s, k⟩
    · simpa [h, full] using row_one
    · simpa [h, full] using row_col (fun i => sg_abs (s i)) k
  data := by
    refine ⟨(Fin n → Bool) × Fin n, inferInstance, fun b => φ.symm (some b),
      fun b i => sg (b.1 i), fun b => b.2, 2 ^ n, by positivity, ?_, ?_, ?_⟩
    · rintro ⟨s, k⟩
      simp only [Equiv.apply_symm_apply, full, col_single]
    · intro i j
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, sg_sum]
      split_ifs <;> simp
    · intro i
      rw [Fintype.sum_prod_type]
      simp

/-- **Main theorem.** For every dimension `n ≥ 1` there is a finite set of real `n × n` matrices
with joint spectral radius `1` for which, for every path length `M`, the least rate certified by
path-dependent quadratic Lyapunov functions is exactly `n ^ (1 / (2 (M + 1)))`. -/
theorem tight (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ), IsJSR A 1 ∧
      ∀ M : ℕ, IsLeast {r : ℝ | 0 < r ∧ Cert A M r} ((n : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) :=
  ⟨_, _, attains hn (worst_full n (Fintype.equivFin _).symm)⟩

/-- The case `M = 1` with the inequalities (5.1) of the source: Theorem 5.4 is attained. -/
theorem tight_one (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ), IsJSR A 1 ∧
      IsLeast {r : ℝ | 0 < r ∧ ∃ P : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (P i).PosDef) ∧
        ∀ i j, (r ^ 2 • P i - (A i)ᵀ * P j * A i).PosSemidef} ((n : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨m, A, h1, h2⟩ := tight n hn
  refine ⟨m, A, h1, ?_⟩
  have h := h2 1
  simp only [cert_one_iff] at h
  norm_num at h ⊢
  exact h

/-- The same sets are worst cases for the dual graph. -/
theorem tight_dual (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ), IsJSR A 1 ∧
      ∀ (M : ℕ) (r : ℝ), 0 < r → CertDual A M r → (n : ℝ) ^ (1 / (2 * (M + 1) : ℝ)) ≤ r :=
  have h := worst_full n (Fintype.equivFin _).symm
  ⟨_, _, jsr_one hn h, fun _ _ h0 hr => lower_dual hn h h0 hr⟩

/-- With a Hadamard matrix `H`, the `n + 1` matrices `1` and `hₖ eₖᵀ` (`hₖ` row `k` of `H`)
are enough. -/
theorem tight_hadamard (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ i j, |H i j| = 1)
    (h2 : Hᵀ * H = (n : ℝ) • 1) :
    let A : Option (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun a => a.elim 1 fun k => col (H k) k
    IsJSR A 1 ∧
      ∀ M : ℕ, IsLeast {r : ℝ | 0 < r ∧ Cert A M r} ((n : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) := by
  intro A
  refine attains hn ⟨⟨none, rfl⟩, ?_, ?_⟩
  · rintro (_ | k)
    · exact row_one
    · exact row_col (h1 k) k
  · refine ⟨Fin n, inferInstance, some, fun k => H k, id, 1, one_pos,
      fun k => col_single _ _, fun i j => ?_, fun i => by simp⟩
    have := congrFun (congrFun h2 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- **Dimension two, three matrices.** The pair of Example 5.2 of arXiv:1111.3427, for which the
path-dependent estimate is exact, becomes a worst case once the identity is added. -/
theorem tight_two :
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![1, 0; 1, 0], !![0, 1; 0, -1]]
    IsJSR A 1 ∧
      ∀ M : ℕ, IsLeast {r : ℝ | 0 < r ∧ Cert A M r} ((2 : ℝ) ^ (1 / (2 * (M + 1) : ℝ))) := by
  intro A
  have h : Worst A := by
    refine ⟨⟨0, rfl⟩, ?_, ?_⟩
    · intro a i
      fin_cases a <;> fin_cases i <;> simp [A, Matrix.one_apply]
    · refine ⟨Fin 2, inferInstance, ![1, 2], ![![1, 1], ![1, -1]], id, 1, one_pos, ?_, ?_, ?_⟩
      · intro b; fin_cases b <;> ext i <;> fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
      · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      · intro i; fin_cases i <;> simp
  have := attains two_pos h
  simpa using this

/-! ### Two matrices in dimension two -/

/-- Example 5.2 of the source: without the identity, path length one certifies every rate above
the joint spectral radius `1`. -/
theorem pair_exact {r : ℝ} (hr : 1 < r) :
    Cert ![!![1, 0; 1, 0], !![0, 1; 0, (-1 : ℝ)]] 1 r := by
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    intro a b ha hb
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      nlinarith [mul_nonneg ha (sq_nonneg (x 0)), mul_nonneg hb (sq_nonneg (x 1))]
  have hp : ∀ a b : ℝ, 0 < a → 0 < b → (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    intro a b ha hb
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (by ext i; fin_cases i; exacts [hc.1, hc.2])
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rcases h0 with h0 | h0
      · nlinarith [mul_pos ha (sq_pos_of_ne_zero h0), mul_nonneg hb.le (sq_nonneg (x 1))]
      · nlinarith [mul_pos hb (sq_pos_of_ne_zero h0), mul_nonneg ha.le (sq_nonneg (x 0))]
  rw [cert_one_iff]
  refine ⟨![!![1, 0; 0, r ^ 2 - 1], !![r ^ 2 - 1, 0; 0, 1]], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hp _ _ one_pos hr2
    · exact hp _ _ hr2 one_pos
  · intro i j
    fin_cases i <;> fin_cases j
    · convert hd 0 (r ^ 2 * (r ^ 2 - 1)) le_rfl (by positivity) using 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert hd 0 (r ^ 2 * (r ^ 2 - 1)) le_rfl (by positivity) using 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert hd (r ^ 2 * (r ^ 2 - 1)) 0 (by positivity) le_rfl using 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert hd (r ^ 2 * (r ^ 2 - 1)) 0 (by positivity) le_rfl using 1
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma pair_jsr : IsJSR ![!![0, -1; 1, 0], !![0, 1; 0, (1 : ℝ)]] 1 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] with hJ
  have hrJ : Row J := by intro i; fin_cases i <;> simp [hJ]
  refine jsr_of two_pos (fun a => ?_) 0 fun k => ?_
  · fin_cases a
    · exact hrJ
    · intro i; fin_cases i <;> simp
  · change 1 ≤ nrm (J ^ k)
    have h4 : J ^ 4 = 1 := by
      rw [show J ^ 4 = J * J * (J * J) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hJ]
    have hpow : ∀ m, Row (J ^ m) := by
      intro m
      induction m with
      | zero => simpa using row_one
      | succ m ih => rw [pow_succ]; exact ih.mul hrJ
    have h : J ^ k * J ^ (3 * k) = 1 := by
      rw [← pow_add, show k + 3 * k = 4 * k by ring, pow_mul, h4, one_pow]
    have h0 := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply] at h0
    have hent : ∀ j, |(J ^ (3 * k)) j 0| ≤ 1 := fun j =>
      (Finset.single_le_sum (f := fun l => |(J ^ (3 * k)) j l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ 0)).trans (hpow _ j)
    calc (1 : ℝ) = |∑ j, (J ^ k) 0 j * (J ^ (3 * k)) j 0| := by rw [h0]; simp
      _ ≤ ∑ j, |(J ^ k) 0 j * (J ^ (3 * k)) j 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(J ^ k) 0 j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hent j)
      _ ≤ nrm (J ^ k) := le_ciSup (f := fun i => ∑ j, |(J ^ k) i j|) (Set.finite_range _).bddAbove 0

/-- The rotation by a right angle and the rank-one projection `(1,1)ᵀ(0,1)`, of joint spectral radius
one (`pair_jsr`): path length one certifies no rate below `√1.296 > 1.138`. -/
theorem pair_lower {r : ℝ}
    (h : Cert ![!![0, -1; 1, 0], !![0, 1; 0, 1]] 1 r) : (1.296 : ℝ) ≤ r ^ 2 := by
  obtain ⟨P, hpos, hP⟩ := h
  by_contra hlt
  push Not at hlt
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] with hJ
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1] with hB
  -- nodes: `p` is the form of the rotation, `s` that of the projection
  set p := P fun _ => 0 with hp
  set s := P fun _ => 1 with hs
  have e1 : ∀ x, qf p (B *ᵥ x) ≤ r ^ 2 * qf s x := by
    intro x
    have := edge (hP ![0, 1]) x
    have a1 : (Fin.tail (![0, 1] : Fin 2 → Fin 2)) = fun _ => 1 := by
      funext t; fin_cases t; rfl
    have a2 : (Fin.init (![0, 1] : Fin 2 → Fin 2)) = fun _ => 0 := by
      funext t; fin_cases t; rfl
    rw [a1, a2] at this
    exact this
  have e2 : ∀ x, qf s (J *ᵥ x) ≤ r ^ 2 * qf p x := by
    intro x
    have := edge (hP ![1, 0]) x
    have a1 : (Fin.tail (![1, 0] : Fin 2 → Fin 2)) = fun _ => 0 := by
      funext t; fin_cases t; rfl
    have a2 : (Fin.init (![1, 0] : Fin 2 → Fin 2)) = fun _ => 1 := by
      funext t; fin_cases t; rfl
    rw [a1, a2] at this
    exact this
  have e3 : ∀ x, qf p (J *ᵥ x) ≤ r ^ 2 * qf p x := by
    intro x
    have := edge (hP ![0, 0]) x
    have a1 : (Fin.tail (![0, 0] : Fin 2 → Fin 2)) = fun _ => 0 := by
      funext t; fin_cases t; rfl
    have a2 : (Fin.init (![0, 0] : Fin 2 → Fin 2)) = fun _ => 0 := by
      funext t; fin_cases t; rfl
    rw [a1, a2] at this
    exact this
  have sym : p 1 0 = p 0 1 := by
    have := (hpos fun _ => 0).isHermitian.apply 0 1
    simpa using this
  have form : ∀ a b : ℝ, qf p ![a, b] = p 0 0 * a ^ 2 + 2 * p 0 1 * a * b + p 1 1 * b ^ 2 := by
    intro a b
    simp [qf, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sym]; ring
  have nn : ∀ a b : ℝ, 0 ≤ qf p ![a, b] := fun a b => by
    simpa [qf] using (hpos fun _ => 0).posSemidef.dotProduct_mulVec_nonneg ![a, b]
  have h11 : 0 < p 1 1 := (hpos _).diag_pos
  have hr : 0 ≤ r ^ 2 := sq_nonneg r
  have Bv : ∀ a b : ℝ, B *ᵥ ![a, b] = ![b, b] := by
    intro a b; ext i; fin_cases i <;> simp [hB, Matrix.mulVec, dotProduct]
  have Jv : ∀ a b : ℝ, J *ᵥ ![a, b] = ![-b, a] := by
    intro a b; ext i; fin_cases i <;> simp [hJ, Matrix.mulVec, dotProduct]
  have f1 := e1 ![-(27 / 250), 1]
  have f2 := e2 ![1, 27 / 250]
  have f3 := e3 ![1, 1219 / 500]
  rw [Bv] at f1
  rw [Jv] at f2 f3
  have X := nn 1 (27 / 250)
  have Y := nn 1 (1219 / 500)
  have g1 : qf p ![1, 1] ≤ 1.296 ^ 2 * qf p ![1, 27 / 250] := by
    calc _ ≤ _ := f1
      _ ≤ r ^ 2 * (r ^ 2 * qf p ![1, 27 / 250]) := mul_le_mul_of_nonneg_left f2 hr
      _ = (r ^ 2) ^ 2 * qf p ![1, 27 / 250] := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hlt.le 2) X
  have g3 : qf p ![-(1219 / 500), 1] ≤ 1.296 * qf p ![1, 1219 / 500] :=
    f3.trans (mul_le_mul_of_nonneg_right hlt.le Y)
  have Z := nn 1 (-(54548 / 131185))
  rw [form] at g1 g3 Z
  rw [form] at g1 g3
  norm_num at g1 g3 Z
  linarith

end OAMD.PathTight
