import Main
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fintype

/-! Conjectures 2.13 and 4.13 of D. Best and I. M. Wanless, *Parity of transversals of Latin squares*, Algebraic
Combinatorics 3 (2020) 539-557 (Conjectures 15 and 44 in arXiv:1912.11230v1), restated from scratch. The definitions
below do not use those of `Main.lean`. Rows, columns and symbols are the numbers `0, ..., n-1`.

* `Latin`: each symbol occurs exactly once in each row and exactly once in each column.
* A diagonal is a permutation `σ`; its cells are `(i, σ i)`. Its weight is the number of different symbols on it.
* `E m`: the number of diagonals of weight `m`. So `E n` is the number of transversals.
* `t i j`: the number of transversals of the array without row `i` and column `j`, as bijections from the other rows to
  the other columns whose cells carry different symbols.
* `N r`: the number of diagonals of weight `n - 1` on which the symbol of row `r` also occurs in another row.
* `R k`: the sum of the permanents of the zero-one matrices obtained by setting `k` symbols to 1 and the others to 0.
* `Typ a b c`: the number of transversals for which the permutations row -> column, column -> symbol and
  symbol -> row have signs `a`, `b`, `c`. Sign `1` is parity 0 in the source, and `-1` is parity 1.
* `Epm`: the number of transversals with row -> column even, minus the number with row -> column odd. -/

open Equiv Finset

namespace Audit

variable {n : ℕ} (L : Fin n → Fin n → Fin n)

def Latin : Prop := (∀ i k, ∃! j, L i j = k) ∧ ∀ j k, ∃! i, L i j = k

noncomputable def weight (σ : Perm (Fin n)) : ℕ := (Set.range fun i => L i (σ i)).ncard

noncomputable def E (m : ℕ) : ℕ := Nat.card {σ : Perm (Fin n) // weight L σ = m}

noncomputable def t (i j : Fin n) : ℕ :=
  Nat.card {e : {k : Fin n // k ≠ i} ≃ {l : Fin n // l ≠ j} // Function.Injective fun k : {k : Fin n // k ≠ i} => L k (e k)}

noncomputable def N (r : Fin n) : ℕ :=
  Nat.card {σ : Perm (Fin n) // weight L σ = n - 1 ∧ ∃ r', r' ≠ r ∧ L r' (σ r') = L r (σ r)}

def R (k : ℕ) : ℕ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ σ : Perm (Fin n), ∏ i, if L i (σ i) ∈ S then 1 else 0

/-- Auxiliary: transversals by the signs of row -> column and row -> symbol. -/
noncomputable def W (a b : ℤˣ) : ℕ :=
  Nat.card {x : Perm (Fin n) × Perm (Fin n) // (∀ i, x.2 i = L i (x.1 i)) ∧ Perm.sign x.1 = a ∧ Perm.sign x.2 = b}

noncomputable def Typ (a b c : ℤˣ) : ℕ :=
  Nat.card {x : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) //
    (∀ i, x.2.1 (x.1 i) = L i (x.1 i) ∧ x.2.2 (x.2.1 (x.1 i)) = i) ∧
      Perm.sign x.1 = a ∧ Perm.sign x.2.1 = b ∧ Perm.sign x.2.2 = c}

open Classical in
/-- Even transversals minus odd transversals. -/
noncomputable def Epm : ℤ := ∑ σ : Perm (Fin n), if weight L σ = n then ((Perm.sign σ : ℤˣ) : ℤ) else 0

variable {L}

theorem latin_iff (h : Latin L) : OAMD.LatinParity.IsLatin L :=
  ⟨fun i _ y e => (h.1 i (L i y)).unique e rfl, fun j _ y e => (h.2 j (L y j)).unique e rfl⟩

variable (L)

theorem weight_eq (σ : Perm (Fin n)) : weight L σ = (OAMD.LatinParity.symbols L σ).card := by
  rw [weight, ← Set.ncard_coe_finset]
  congr 1
  simp [OAMD.LatinParity.symbols]

theorem E_eq (m : ℕ) : E L m = OAMD.LatinParity.E L m := by
  rw [E, Nat.card_eq_fintype_card, Fintype.card_subtype, OAMD.LatinParity.E]
  simp only [weight_eq]

theorem N_eq (r : Fin n) : N L r = OAMD.LatinParity.N L r := by
  rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype, OAMD.LatinParity.N]
  simp only [weight_eq]

theorem W_eq (a b : ℤˣ) : W L a b = OAMD.LatinParity.W L a b := by
  rw [W, Nat.card_eq_fintype_card, Fintype.card_subtype, OAMD.LatinParity.W]

theorem Epm_eq : Epm L = OAMD.LatinParity.Esgn L := by
  rw [Epm, OAMD.LatinParity.Esgn, sum_filter]
  simp only [weight_eq]

theorem t_eq (i j : Fin n) : t L i j = OAMD.LatinParity.t L i j := by
  classical
  have h1 : OAMD.LatinParity.t L i j = Nat.card {σ : Perm (Fin n) //
      σ i = j ∧ Set.InjOn (fun k => L k (σ k)) {i}ᶜ} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, OAMD.LatinParity.t]
  rw [h1, t]
  symm
  have key : ∀ σ : Perm (Fin n), σ i = j → ∀ k, k ≠ i ↔ σ k ≠ j := fun σ h k => by
    rw [← h]; exact σ.injective.ne_iff.symm
  refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨σ.1.subtypeEquiv (key σ.1 σ.2.1), fun a b hab =>
    Subtype.ext (σ.2.2 (Set.mem_compl_singleton_iff.2 a.2) (Set.mem_compl_singleton_iff.2 b.2) hab)⟩) ⟨?_, ?_⟩)
  · rintro ⟨σ, hσ, h2⟩ ⟨τ, hτ, h3⟩ he
    refine Subtype.ext (Equiv.ext fun k => ?_)
    by_cases hk : k = i
    · rw [hk]; exact hσ.trans hτ.symm
    · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Subtype.val he) ⟨k, hk⟩)
  · rintro ⟨e, he⟩
    refine ⟨⟨e.extendSubtype, ?_, ?_⟩, ?_⟩
    · have := e.extendSubtype_not_mem i (by simp)
      simpa using this
    · intro a ha b hb hab
      have hab : L a (e.extendSubtype a) = L b (e.extendSubtype b) := hab
      rw [e.extendSubtype_apply_of_mem a ha, e.extendSubtype_apply_of_mem b hb] at hab
      exact congrArg Subtype.val (@he ⟨a, ha⟩ ⟨b, hb⟩ hab)
    · refine Subtype.ext (Equiv.ext fun k => Subtype.ext ?_)
      exact e.extendSubtype_apply_of_mem k.1 k.2

theorem Typ_eq (a c : ℤˣ) : Typ L a (a * c) c = W L a c := by
  have hs : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  refine Nat.card_congr
    { toFun := fun x => ⟨(x.1.1, x.1.2.2⁻¹), fun i => ?_, x.2.2.1, ?_⟩
      invFun := fun x => ⟨(x.1.1, x.1.2 * x.1.1⁻¹, x.1.2⁻¹), fun i => ⟨?_, ?_⟩, x.2.2.1, ?_, ?_⟩
      left_inv := fun x => ?_
      right_inv := fun x => ?_ }
  · obtain ⟨⟨p, q, s⟩, h, -⟩ := x
    have := h i
    simp only at this ⊢
    rw [Perm.inv_eq_iff_eq, ← this.1]; exact this.2.symm
  · simpa using x.2.2.2.2
  · simpa using x.2.1 i
  · simp
  · rw [Perm.sign_mul, Perm.sign_inv, x.2.2.1, x.2.2.2, mul_comm]
  · simpa using x.2.2.2
  · obtain ⟨⟨p, q, s⟩, h, -⟩ := x
    refine Subtype.ext (Prod.ext rfl (Prod.ext (Equiv.ext fun k => ?_) (inv_inv s)))
    have := (h (p⁻¹ k)).2
    rw [show p (p⁻¹ k) = k from p.apply_symm_apply k] at this
    simp only [Perm.mul_apply]
    rw [Perm.inv_eq_iff_eq]; exact this.symm
  · exact Subtype.ext (Prod.ext rfl (inv_inv _))

/-- All congruences for an even order `n = 2 m`, in terms of the parity of one number `t i j`. -/
theorem congruences {m : ℕ} (hm : n = 2 * m) (hL : Latin L) (i j : Fin n) :
    (∀ i' j', t L i' j' % 2 = t L i j % 2) ∧ (∀ r, N L r % 4 = 2 * t L i j % 4) ∧
      E L (n - 1) % 4 = 2 * t L i j % 4 ∧ E L (n - 2) % 2 = (m + 1) * t L i j % 2 ∧
      E L n % 4 = (n + 2) * t L i j % 4 ∧ (4 : ℤ) ∣ Epm L - (n + 2) * t L i j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OAMD.LatinParity.main hm L (latin_iff hL) i j
  simp only [E_eq, t_eq, N_eq, Epm_eq]
  exact ⟨h1, h2, h3, h4, h5, Int.modEq_iff_dvd.1 h6.symm⟩

/-- Conjecture 2.13 (15 in the preprint), for every positive even order. The numbers of transversals of types
000, 011, 101 and 110 are `w`, `x`, `y` and `z`. -/
theorem conjecture_2_13 (hpos : 0 < n) (hn : n % 2 = 0) (hL : Latin L) :
    (4 : ℤ) ∣ (E L n : ℤ) - Epm L ∧
      let w := Typ L 1 1 1; let x := Typ L 1 (-1) (-1); let y := Typ L (-1) 1 (-1); let z := Typ L (-1) (-1) 1
      w % 2 = x % 2 ∧ x % 2 = y % 2 ∧ y % 2 = z % 2 := by
  obtain ⟨h1, h2⟩ := OAMD.LatinParity.conjecture_15 hpos (Nat.even_iff.2 hn) L (latin_iff hL)
  have e1 : Typ L 1 1 1 = W L 1 1 := by
    have := Typ_eq L 1 1; rwa [show (1 : ℤˣ) * 1 = 1 by decide] at this
  have e2 : Typ L 1 (-1) (-1) = W L 1 (-1) := by
    have := Typ_eq L 1 (-1); rwa [show (1 : ℤˣ) * -1 = -1 by decide] at this
  have e3 : Typ L (-1) 1 (-1) = W L (-1) (-1) := by
    have := Typ_eq L (-1) (-1); rwa [show (-1 : ℤˣ) * -1 = 1 by decide] at this
  have e4 : Typ L (-1) (-1) 1 = W L (-1) 1 := by
    have := Typ_eq L (-1) 1; rwa [show (-1 : ℤˣ) * 1 = -1 by decide] at this
  simp only [e1, e2, e3, e4, E_eq, Epm_eq, W_eq]
  exact ⟨Int.modEq_iff_dvd.1 h1.symm, h2 _ _ _ _, h2 _ _ _ _, h2 _ _ _ _⟩

/-- Conjecture 4.13 (44 in the preprint), both cases, including display (17). -/
theorem conjecture_4_13 (hL : Latin L) (i j r : Fin n) :
    (n % 4 = 0 → E L n % 4 = E L (n - 1) % 4 ∧ E L (n - 1) % 4 = 2 * E L (n - 2) % 4 ∧
      2 * E L (n - 2) % 4 = 2 * t L i j % 4 ∧ 2 * t L i j % 4 = N L r % 4 ∧
      (∑ k ∈ Icc 1 n with Odd k, R L k) % 4 = 0 ∧ (∑ k ∈ Icc 1 n with Even k, R L k) % 4 = E L n % 4) ∧
    (n % 4 = 2 → E L (n - 1) % 4 = 2 * t L i j % 4 ∧ 2 * t L i j % 4 = N L r % 4) := by
  have hpos : 0 < n := i.pos
  simp only [E_eq, t_eq, N_eq]
  exact ⟨fun hn => OAMD.LatinParity.conjecture_44_zero hpos (Nat.dvd_of_mod_eq_zero hn) L (latin_iff hL) i j r,
    fun hn => OAMD.LatinParity.conjecture_44_two hn L (latin_iff hL) i j r⟩

/-- The square of order two with rows 01 and 10. -/
def two : Fin 2 → Fin 2 → Fin 2 := fun i j => i + j

/-- A check of the definitions on this square. -/
theorem order_two : Latin two ∧ t two 0 0 = 1 ∧ N two 0 = 2 ∧ E two 1 = 2 ∧ E two 2 = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold ExistsUnique; decide
  · unfold ExistsUnique; decide
  · rw [t_eq, OAMD.LatinParity.t, card_eq_one]
    refine ⟨1, ?_⟩
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      revert h; revert σ; decide
    · rintro rfl
      refine ⟨rfl, fun a ha b hb _ => ?_⟩
      have ha : a ≠ 0 := ha
      have hb : b ≠ 0 := hb
      omega
  · rw [N_eq]; decide
  · rw [E_eq]; decide
  · rw [E_eq]; decide

end Audit

#print axioms Audit.congruences
#print axioms Audit.conjecture_2_13
#print axioms Audit.conjecture_4_13
#print axioms Audit.order_two
