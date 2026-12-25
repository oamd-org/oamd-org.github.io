import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic

/-!
# Extremal `p`-singular families in `GL n q`

Let `K` be a finite field with `q` elements and characteristic `p`. A family of matrices in
`GL n K` is `p`-singular if the quotient of any two distinct members has order divisible by `p`.
Conjecture 17 of arXiv:2601.12613v1 says that the largest such families are the double translates
`a P b` of the Sylow `p`-subgroups `P`. A counterexample in `GL 2 3`, with a Lean proof, was
published by the GitHub user Javiops on 4 December 2026. This file proves:

* `sylowExtremal_GL_iff`: for `n ≥ 2` the statement is true if and only if `q = 2` and `n ≤ 3`;
* `hasTwist_GL`: in all other cases some family of the size of `P` is not a double translate;
* `scalarSylowExtremal_GL_iff`: for `n ≥ 3`, allowing the members to be multiplied by scalars
  does not help: that version is true if and only if `q = 2` and `n = 3`;
* `hasTwist_perm`: for `p = 2` the construction also works in the symmetric group on `n ≥ 5` points.
-/

namespace OAMD.SylowTwist

open scoped Classical

/-- Distinct members have a quotient whose order is divisible by `p`. -/
def IsFamily {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g ≠ h → p ∣ orderOf (g * h⁻¹)

/-- A `p`-singular family of largest size. -/
def IsExtremal {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  IsFamily p F ∧ ∀ F' : Finset G, IsFamily p F' → F'.card ≤ F.card

/-- `F = a P b` for a Sylow `p`-subgroup `P`. -/
def IsDoubleTranslate {G : Type*} [Group G] (p : ℕ) (F : Finset G) : Prop :=
  ∃ (P : Sylow p G) (a b : G), ∀ x : G, x ∈ F ↔ ∃ u ∈ P, x = a * u * b

/-- The extremal `p`-singular families are exactly the double translates of Sylow subgroups. -/
def SylowExtremal (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ F : Finset G, IsExtremal p F ↔ IsDoubleTranslate p F

/-- A `p`-singular family with exactly as many members as a Sylow `p`-subgroup which is not a
double translate of one. -/
def HasTwist (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ F : Finset G, IsFamily p F ∧ (∀ P : Sylow p G, F.card = Nat.card P) ∧ ¬ IsDoubleTranslate p F

variable {G : Type*} [Group G] {p : ℕ}

lemma dvd_orderOf_of_mem_sylow [Fact p.Prime] (P : Sylow p G) {g : G} (hg : g ∈ P) (h1 : g ≠ 1) :
    p ∣ orderOf g := by
  obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
  have hk' : g ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one hk')
  rcases j with _ | j
  · exact absurd (orderOf_eq_one_iff.1 (by simpa using hj)) h1
  · rw [hj]; exact dvd_pow_self p (Nat.succ_ne_zero j)

lemma translate_card [Finite G] (P : Sylow p G) (a b : G) (F : Finset G)
    (hF : ∀ x : G, x ∈ F ↔ ∃ u ∈ P, x = a * u * b) : F.card = Nat.card P := by
  have h1 : F.card = Nat.card {x // x ∈ F} := by simp
  rw [h1]
  refine (Nat.card_congr (Equiv.ofBijective (fun u : P => (⟨a * u * b,
    (hF _).2 ⟨u, u.2, rfl⟩⟩ : {x // x ∈ F})) ⟨?_, ?_⟩)).symm
  · intro u v h
    have := congrArg Subtype.val h
    exact Subtype.ext (by simpa using this)
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := (hF x).1 hx
    exact ⟨⟨u, hu⟩, rfl⟩

lemma translate_family [Fact p.Prime] (P : Sylow p G) (a b : G) (F : Finset G)
    (hF : ∀ x : G, x ∈ F ↔ ∃ u ∈ P, x = a * u * b) : IsFamily p F := by
  intro g hg h hh hne
  obtain ⟨u, hu, rfl⟩ := (hF g).1 hg
  obtain ⟨v, hv, rfl⟩ := (hF h).1 hh
  have e : a * u * b * (a * v * b)⁻¹ = a * (u * v⁻¹) * a⁻¹ := by group
  rw [e, show a * (u * v⁻¹) * a⁻¹ = MulAut.conj a (u * v⁻¹) from rfl,
    MulEquiv.orderOf_eq]
  refine dvd_orderOf_of_mem_sylow P (mul_mem hu (inv_mem hv)) ?_
  intro h1
  exact hne (by rw [mul_inv_eq_one.1 h1])

/-- A double translate containing `1` is a Sylow subgroup. -/
lemma translate_one (P : Sylow p G) (a b : G) (F : Finset G)
    (hF : ∀ x : G, x ∈ F ↔ ∃ u ∈ P, x = a * u * b) (h1 : (1 : G) ∈ F) :
    ∃ Q : Sylow p G, ∀ x, x ∈ F ↔ x ∈ Q := by
  obtain ⟨u, hu, h⟩ := (hF 1).1 h1
  refine ⟨a • P, fun x => ?_⟩
  have hb : b = u⁻¹ * a⁻¹ := by
    have : b = (a * u)⁻¹ := (inv_eq_of_mul_eq_one_right h.symm).symm
    rw [this]; group
  have hmem : x ∈ a • P ↔ a⁻¹ * x * a ∈ P := by
    change x ∈ ((a • P : Sylow p G) : Subgroup G) ↔ _
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [MulAut.smul_def, MulAut.conj_inv_apply]; exact Iff.rfl
  rw [hmem, hF]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have : a⁻¹ * (a * v * b) * a = v * u⁻¹ := by rw [hb]; group
    rw [this]; exact mul_mem hv (inv_mem hu)
  · intro hx
    exact ⟨a⁻¹ * x * a * u, mul_mem hx hu, by rw [hb]; group⟩

/-- A family of Sylow size through `1` which is not a Sylow subgroup is not a double translate. -/
lemma hasTwist_of_family [Finite G] [Fact p.Prime] (P : Sylow p G) (F : Finset G)
    (hF : IsFamily p F) (hc : F.card = Nat.card P) (h1 : (1 : G) ∈ F)
    (hn : ∀ Q : Sylow p G, ¬ ∀ x, x ∈ F ↔ x ∈ Q) : HasTwist p G := by
  refine ⟨F, hF, fun Q => ?_, ?_⟩
  · rw [hc, P.card_eq_multiplicity, Q.card_eq_multiplicity]
  · rintro ⟨Q, a, b, hQ⟩
    obtain ⟨R, hR⟩ := translate_one Q a b F hQ h1
    exact hn R hR

/-- A twisted family refutes the property, whatever the largest size is. -/
lemma HasTwist.not_sylowExtremal [Finite G] [Fact p.Prime] (h : HasTwist p G) :
    ¬ SylowExtremal p G := by
  intro H
  obtain ⟨F, hF, hc, hn⟩ := h
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let E : Finset G := (Set.toFinite (P : Set G)).toFinset
  have hE : ∀ x : G, x ∈ E ↔ ∃ u ∈ P, x = 1 * u * 1 := by intro x; simp [E]
  have hex := (H E).2 ⟨P, 1, 1, hE⟩
  have hcE := translate_card P 1 1 E hE
  exact hn ((H F).1 ⟨hF, fun F' h' => by rw [hc P, ← hcE]; exact hex.2 F' h'⟩)

/-- Scalar twist: if `p ∣ |G|`, a central `z ≠ 1` with `z ^ m = 1`, `p ∤ m`, gives a twisted family. -/
theorem hasTwist_of_central [Finite G] [Fact p.Prime] (z : G) (hz : ∀ g, z * g = g * z)
    (hz1 : z ≠ 1) (m : ℕ) (hm : ¬ p ∣ m) (hzm : z ^ m = 1) (hp : p ∣ Nat.card G) :
    HasTwist p G := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hpp : p.Prime := Fact.out
  -- `z` times a nontrivial element of `P` is `p`-singular
  have key : ∀ v ∈ P, v ≠ 1 → p ∣ orderOf (z * v) := by
    intro v hv hv1
    have hc : Commute z v := hz v
    have h := pow_orderOf_eq_one (z * v)
    have h2 : v ^ (orderOf (z * v) * m) = 1 := by
      have h3 : (z * v) ^ (orderOf (z * v) * m) = 1 := by rw [pow_mul, h, one_pow]
      rw [hc.mul_pow, mul_comm (orderOf (z * v)) m, pow_mul z, hzm, one_pow, one_mul] at h3
      rwa [mul_comm]
    have h4 := (dvd_orderOf_of_mem_sylow P hv hv1).trans (orderOf_dvd_of_pow_eq_one h2)
    exact (hpp.dvd_mul.1 h4).resolve_right hm
  have hzP : ∀ Q : Sylow p G, z ∉ Q := by
    intro Q hQ
    exact hm ((dvd_orderOf_of_mem_sylow Q hQ hz1).trans (orderOf_dvd_of_pow_eq_one hzm))
  obtain ⟨u₀, hu₀, hu1⟩ : ∃ u ∈ P, u ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hbot : (P : Subgroup G) = ⊥ := (Subgroup.eq_bot_iff_forall _).2 hcon
    exact P.ne_bot_of_dvd_card hp hbot
  let f : P → G := fun u => if (u : G) = u₀ then z * u else u
  have hf0 : ∀ u : P, (u : G) ≠ u₀ → f u = u := fun u h => by simp [f, h]
  have hf1 : ∀ u : P, (u : G) = u₀ → f u = z * u₀ := fun u h => by simp [f, h]
  have hquot : ∀ u v : P, u ≠ v → p ∣ orderOf (f u * (f v)⁻¹) := by
    intro u v huv
    have hne : (u : G) ≠ v := fun h => huv (Subtype.ext h)
    by_cases hu : (u : G) = u₀ <;> by_cases hv : (v : G) = u₀
    · exact absurd (hu.trans hv.symm) hne
    · rw [hf1 u hu, hf0 v hv, mul_assoc]
      exact key _ (mul_mem hu₀ (inv_mem v.2)) (fun h => hv (mul_inv_eq_one.1 h).symm)
    · rw [hf0 u hu, hf1 v hv, ← orderOf_inv, mul_inv_rev, inv_inv, mul_assoc]
      exact key _ (mul_mem hu₀ (inv_mem u.2)) (fun h => hu (mul_inv_eq_one.1 h).symm)
    · rw [hf0 u hu, hf0 v hv]
      exact dvd_orderOf_of_mem_sylow P (mul_mem u.2 (inv_mem v.2))
        (fun h => hne (mul_inv_eq_one.1 h))
  have hinj : Function.Injective f := by
    intro u v h
    by_contra huv
    have := hquot u v huv
    rw [h, mul_inv_cancel, orderOf_one] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  have : Fintype P := Fintype.ofFinite _
  refine hasTwist_of_family P (Finset.univ.image f) ?_ ?_ ?_ ?_
  · intro g hg h hh hne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hh
    exact hquot u v (fun e => hne (by rw [e]))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α := P)).symm
  · refine Finset.mem_image.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [hf0 1 (by simpa using hu1.symm)]; rfl
  · intro Q hQ
    have h : z * u₀ ∈ Q := (hQ _).1 (Finset.mem_image.2 ⟨⟨u₀, hu₀⟩, Finset.mem_univ _, hf1 _ rfl⟩)
    -- both `z * u₀` and `u₀` have `p`-power order, hence so does `z`
    obtain ⟨i, hi⟩ := Q.isPGroup ⟨_, h⟩
    obtain ⟨j, hj⟩ := P.isPGroup ⟨_, hu₀⟩
    have hi' : (z * u₀) ^ p ^ i = 1 := by simpa using congrArg Subtype.val hi
    have hj' : u₀ ^ p ^ j = 1 := by simpa using congrArg Subtype.val hj
    have hc : Commute z u₀ := hz u₀
    have h5 : z ^ p ^ (i + j) = 1 := by
      have h6 : (z * u₀) ^ p ^ (i + j) = 1 := by rw [pow_add, pow_mul, hi', one_pow]
      have h8 : u₀ ^ p ^ (i + j) = 1 := by rw [add_comm, pow_add, pow_mul, hj', one_pow]
      rwa [hc.mul_pow, h8, mul_one] at h6
    have h7 : orderOf z ∣ 1 := by
      have hcop : Nat.Coprime (p ^ (i + j)) m :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).2 hm)
      rw [← hcop]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h5) (orderOf_dvd_of_pow_eq_one hzm)
    exact hz1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h7))

/-- Block twist. -/
theorem hasTwist_of_block [Finite G] [Fact p.Prime] {L : Subgroup G} {A : Type*} [Group A]
    (ψ : L →* A) (hA : ∀ s : A, s ≠ 1 → p ∣ orderOf s) (P : Sylow p G) (hPL : ∀ g ∈ P, g ∈ L)
    (x t k : L) (hx : ψ x = 1) (ht : (t : G) ∈ P) (ht1 : ψ t ≠ 1) (hk : (k : G) ∈ P)
    (hk1 : ψ k = 1) (hxk : ((x * k * x⁻¹ : L) : G) ∉ P) : HasTwist p G := by
  have hpp : p.Prime := Fact.out
  let i : P → L := fun u => ⟨u, hPL _ u.2⟩
  let f : P → L := fun u => if ψ (i u) = 1 then x * i u * x⁻¹ else i u
  have hf0 : ∀ u : P, ψ (i u) ≠ 1 → f u = i u := fun u h => by simp [f, h]
  have hf1 : ∀ u : P, ψ (i u) = 1 → f u = x * i u * x⁻¹ := fun u h => by simp [f, h]
  have hψ : ∀ u : P, ψ (i u) = 1 → ψ (f u) = 1 := fun u h => by rw [hf1 u h]; simp [hx, h]
  have hL : ∀ g : L, ψ g ≠ 1 → p ∣ orderOf (g : G) := fun g h => by
    rw [Subgroup.orderOf_coe]; exact (hA _ h).trans (orderOf_map_dvd ψ g)
  have hPs : ∀ u v : P, u ≠ v → p ∣ orderOf (((i u * (i v)⁻¹ : L)) : G) := by
    intro u v huv
    refine dvd_orderOf_of_mem_sylow P (mul_mem u.2 (inv_mem v.2)) ?_
    exact fun h => huv (Subtype.ext (mul_inv_eq_one.1 h))
  have hquot : ∀ u v : P, u ≠ v → p ∣ orderOf (((f u * (f v)⁻¹ : L)) : G) := by
    intro u v huv
    by_cases hu : ψ (i u) = 1 <;> by_cases hv : ψ (i v) = 1
    · rw [hf1 u hu, hf1 v hv]
      have e : x * i u * x⁻¹ * (x * i v * x⁻¹)⁻¹ = MulAut.conj x (i u * (i v)⁻¹) := by
        simp [MulAut.conj_apply]; group
      rw [e, Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]
      exact hPs u v huv
    · refine hL _ ?_
      rw [map_mul, map_inv, hψ u hu, hf0 v hv, one_mul]; simpa using hv
    · refine hL _ ?_
      rw [map_mul, map_inv, hψ v hv, hf0 u hu, inv_one, mul_one]; exact hu
    · rw [hf0 u hu, hf0 v hv]; exact hPs u v huv
  have hinj : Function.Injective (fun u => ((f u : L) : G)) := by
    intro u v h
    by_contra huv
    have h2 := hquot u v huv
    have h3 : f u = f v := Subtype.ext h
    rw [h3, mul_inv_cancel, Subgroup.coe_one, orderOf_one] at h2
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h2)
  have : Fintype P := Fintype.ofFinite _
  refine hasTwist_of_family P (Finset.univ.image fun u => ((f u : L) : G)) ?_ ?_ ?_ ?_
  · intro g hg h hh hne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hh
    have := hquot u v (fun e => hne (by rw [e]))
    simpa using this
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α := P)).symm
  · refine Finset.mem_image.2 ⟨1, Finset.mem_univ _, ?_⟩
    have h1 : i 1 = 1 := rfl
    have h2 : f 1 = 1 := by rw [hf1 1 (by rw [h1, map_one]), h1]; group
    simp [h2]
  · intro Q hQ
    have htQ : (t : G) ∈ Q := by
      refine (hQ _).1 (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩)
      have : i ⟨t, ht⟩ = t := rfl
      rw [hf0 _ (by rw [this]; exact ht1)]
    have hkQ : ((x * k * x⁻¹ : L) : G) ∈ Q := by
      refine (hQ _).1 (Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩)
      have : i ⟨k, hk⟩ = k := rfl
      rw [hf1 _ (by rw [this]; exact hk1), this]
    have h3 : ((t * (x * k * x⁻¹) : L) : G) ∈ Q := mul_mem htQ hkQ
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 ((hQ _).2 h3)
    have hu' : f u = t * (x * k * x⁻¹) := Subtype.ext hu
    have h4 : ψ (f u) = ψ t := by rw [hu']; simp [hx, hk1]
    have h5 : ψ (i u) ≠ 1 := fun h => ht1 (by rw [← h4, hψ u h])
    rw [hf0 u h5] at hu'
    have h6 : ((x * k * x⁻¹ : L) : G) = (t : G)⁻¹ * u := by
      have : x * k * x⁻¹ = t⁻¹ * i u := by rw [hu']; group
      rw [this]; rfl
    exact hxk (by rw [h6]; exact mul_mem (inv_mem ht) u.2)

/-- Right twist: multiply by `d` those members of `P` that `ψ` does not send to `1`. -/
theorem rightTwist_family {G : Type*} [Group G] {p : ℕ} [Finite G] [Fact p.Prime] {L : Subgroup G}
    {A : Type*} [Group A] (ψ : L →* A) (hA : ∀ s : A, s ≠ 1 → p ∣ orderOf s) (P : Sylow p G)
    (hPL : ∀ g ∈ P, g ∈ L) (d : L) (hd : ψ d = 1) :
    ∃ F : Finset G, IsFamily p F ∧ F.card = Nat.card P ∧
      (∀ u : L, (u : G) ∈ P → ψ u = 1 → (u : G) ∈ F) ∧
      (∀ u : L, (u : G) ∈ P → ψ u ≠ 1 → ((u * d : L) : G) ∈ F) := by
  classical
  have hpp : p.Prime := Fact.out
  let i : P → L := fun u => ⟨u, hPL _ u.2⟩
  let f : P → L := fun u => if ψ (i u) = 1 then i u else i u * d
  have hf0 : ∀ u : P, ψ (i u) = 1 → f u = i u := fun u h => by simp [f, h]
  have hf1 : ∀ u : P, ψ (i u) ≠ 1 → f u = i u * d := fun u h => by simp [f, h]
  have hψ : ∀ u : P, ψ (f u) = ψ (i u) := by
    intro u
    by_cases h : ψ (i u) = 1
    · rw [hf0 u h]
    · rw [hf1 u h, map_mul, hd, mul_one]
  have hL : ∀ g : L, ψ g ≠ 1 → p ∣ orderOf (g : G) := fun g h => by
    rw [Subgroup.orderOf_coe]; exact (hA _ h).trans (orderOf_map_dvd ψ g)
  have hPs : ∀ u v : P, u ≠ v → p ∣ orderOf (((i u * (i v)⁻¹ : L)) : G) := by
    intro u v huv
    refine dvd_orderOf_of_mem_sylow P (mul_mem u.2 (inv_mem v.2)) ?_
    exact fun h => huv (Subtype.ext (mul_inv_eq_one.1 h))
  have hquot : ∀ u v : P, u ≠ v → p ∣ orderOf (((f u * (f v)⁻¹ : L)) : G) := by
    intro u v huv
    by_cases huv' : ψ (i u) = ψ (i v)
    · have e : f u * (f v)⁻¹ = i u * (i v)⁻¹ := by
        by_cases hu : ψ (i u) = 1
        · rw [hf0 u hu, hf0 v (huv'.symm.trans hu)]
        · rw [hf1 u hu, hf1 v (fun h => hu (huv'.trans h))]; group
      rw [e]; exact hPs u v huv
    · refine hL _ ?_
      rw [map_mul, map_inv, hψ, hψ]
      exact fun h => huv' (mul_inv_eq_one.1 h)
  have hinj : Function.Injective (fun u => ((f u : L) : G)) := by
    intro u v h
    by_contra huv
    have h2 := hquot u v huv
    have h3 : f u = f v := Subtype.ext h
    rw [h3, mul_inv_cancel, Subgroup.coe_one, orderOf_one] at h2
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h2)
  have : Fintype P := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun u => ((f u : L) : G), ?_, ?_, ?_, ?_⟩
  · intro g hg h hh hne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hh
    have := hquot u v (fun e => hne (by rw [e]))
    simpa using this
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α := P)).symm
  · intro u hu h
    exact Finset.mem_image.2 ⟨⟨(u : G), hu⟩, Finset.mem_univ _,
      congrArg Subtype.val (hf0 ⟨(u : G), hu⟩ h)⟩
  · intro u hu h
    exact Finset.mem_image.2 ⟨⟨(u : G), hu⟩, Finset.mem_univ _,
      congrArg Subtype.val (hf1 ⟨(u : G), hu⟩ h)⟩

end OAMD.SylowTwist

namespace OAMD.SylowTwist
open Matrix Module

section Card
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Finite V]

attribute [local instance] Fintype.ofFinite in
/-- Number of linearly independent `k`-tuples (argument as in Mathlib's `card_linearIndependent`). -/
theorem card_li {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card { s : Fin k → V // LinearIndependent K s } =
      ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  rw [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
      have : Unique { s : Fin 0 → V // (⊤ : Submodule K (Fin 0 →₀ K)) = ⊥ } :=
        uniqueOfSubsingleton ⟨0, Subsingleton.elim ..⟩
      simp_rw [linearIndependent_iff_ker, Finsupp.linearCombination_fin_zero, LinearMap.ker_zero,
        Finset.univ_eq_empty, Finset.prod_empty, Fintype.card_unique]
  | succ k ih =>
      have (s : { s : Fin k → V // LinearIndependent K s }) :
          Fintype.card ((Submodule.span K (Set.range (s : Fin k → V)))ᶜ : Set (V)) =
          (Fintype.card K) ^ finrank K V - (Fintype.card K) ^ k := by
            rw [Fintype.card_compl_set, Module.card_eq_pow_finrank (K := K)
            (V := ((Submodule.span K (Set.range (s : Fin k → V))) : Set (V)))]
            simp only [SetLike.coe_sort_coe, finrank_span_eq_card s.property, Fintype.card_fin]
            rw [Module.card_eq_pow_finrank (K := K)]
      simp [Fintype.card_congr (equiv_linearIndependent k), Fintype.sum_congr _ _ this,
        ih (Nat.le_of_succ_le hk),
        mul_comm, Fin.prod_univ_succAbove _ (Fin.last k), -Set.fintypeCard_eq_ncard]
end Card

variable {K : Type*} [Field K] [Fintype K]

noncomputable def glEquiv (n : ℕ) :
    GL (Fin n) K ≃ { s : Fin n → Fin n → K // LinearIndependent K s } where
  toFun g := ⟨g.1.col, linearIndependent_col_iff_isUnit.2 g.isUnit⟩
  invFun s := (linearIndependent_col_iff_isUnit (A := (Matrix.of s.1)ᵀ).1 s.2).unit
  left_inv g := by ext; rfl
  right_inv s := by ext; rfl

theorem card_gl (n : ℕ) : Nat.card (GL (Fin n) K) =
    ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) := by
  rw [Nat.card_congr (glEquiv n), card_li (by simp)]
  simp

/-- Upper unitriangular matrices. -/
def unitri (n : ℕ) (K : Type*) [Field K] [Fintype K] : Subgroup (GL (Fin n) K) :=
  let S : Submonoid (GL (Fin n) K) :=
    { carrier := {g | (∀ i j, j < i → g.1 i j = 0) ∧ ∀ i, g.1 i i = 1}
      one_mem' := ⟨fun i j h => by simp [h.ne'], fun i => by simp⟩
      mul_mem' := by
        rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · rw [Units.val_mul, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          rcases lt_or_ge k i with hk | hk
          · rw [g1 i k hk, zero_mul]
          · rw [h1 k j (hij.trans_le hk), mul_zero]
        · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, g2, h2, one_mul]
          · intro k _ hk
            rcases lt_or_gt_of_ne hk with hk | hk
            · rw [g1 i k hk, zero_mul]
            · rw [h1 k i hk, mul_zero]
          · simp }
  { S with
    inv_mem' := by
      intro g hg
      have h : g⁻¹ = g ^ (orderOf g - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [mul_pow_sub_one (orderOf_pos g).ne', pow_orderOf_eq_one]
      show g⁻¹ ∈ S
      rw [h]; exact pow_mem hg _ }

lemma mem_unitri {n : ℕ} {g : GL (Fin n) K} :
    g ∈ unitri n K ↔ (∀ i j, j < i → g.1 i j = 0) ∧ ∀ i, g.1 i i = 1 := Iff.rfl

theorem card_unitri (n : ℕ) :
    Nat.card (unitri n K) = Fintype.card K ^ (∑ i : Fin n, (i : ℕ)) := by
  let f : unitri n K → (∀ j : Fin n, Fin j → K) := fun g j i => g.1.1 ⟨i, i.2.trans j.2⟩ j
  have hf : Function.Bijective f := by
    constructor
    · intro g h hgh
      apply Subtype.ext; apply Units.ext; ext i j
      obtain ⟨g1, g2⟩ := mem_unitri.1 g.2
      obtain ⟨h1, h2⟩ := mem_unitri.1 h.2
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact congrFun (congrFun hgh j) ⟨i, hij⟩
      · rw [g2, h2]
      · rw [g1 i j hij, h1 i j hij]
    · intro v
      let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
        if h : i < j then v j ⟨i, h⟩ else if i = j then 1 else 0
      have h1 : ∀ i j, j < i → M i j = 0 := fun i j h => by
        simp [M, h.not_gt, h.ne']
      have h2 : ∀ i, M i i = 1 := fun i => by simp [M]
      have hdet : M.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular (fun i j h => h1 i j h)]
        simp [h2]
      refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact one_ne_zero), h1, h2⟩, ?_⟩
      funext j i
      show M ⟨i, i.2.trans j.2⟩ j = v j i
      have : (⟨i, i.2.trans j.2⟩ : Fin n) < j := i.2
      simp [M, this]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by simp

variable {p : ℕ} [Fact p.Prime] [CharP K p]

lemma p_dvd_q (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    p ∣ Fintype.card K := (CharP.cast_eq_zero_iff K p _).1 (Nat.cast_card_eq_zero K)

omit [Fact p.Prime] in
lemma isPGroup_unitri (n : ℕ) : IsPGroup p (unitri n K) := by
  obtain ⟨a, -, ha⟩ := FiniteField.card K p
  refine IsPGroup.of_card (n := a * ∑ i : Fin n, (i : ℕ)) ?_
  rw [card_unitri, ha, pow_mul]

lemma not_dvd_index_unitri (n : ℕ) : ¬ p ∣ (unitri n K).index := by
  have hpp : p.Prime := Fact.out
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have h1 := (unitri n K).card_mul_index
  have h2 : ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) =
      Fintype.card K ^ (∑ i : Fin n, (i : ℕ)) *
        ∏ i : Fin n, (Fintype.card K ^ (n - (i : ℕ)) - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' i.2.le]
  rw [card_unitri, card_gl, h2] at h1
  rw [Nat.eq_of_mul_eq_mul_left (pow_pos hq _) h1]
  intro h
  obtain ⟨i, -, hi⟩ := hpp.prime.exists_mem_finset_dvd h
  have hne : n - (i : ℕ) ≠ 0 := by have := i.2; omega
  have h3 : p ∣ Fintype.card K ^ (n - (i : ℕ)) := dvd_pow (p_dvd_q K p) hne
  have h4 := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq) h3).1 hi
  exact hpp.one_lt.ne' (Nat.dvd_one.1 h4)

/-- The upper unitriangular group as a Sylow `p`-subgroup. -/
noncomputable def sylowU (n : ℕ) (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [CharP K p] : Sylow p (GL (Fin n) K) :=
  (isPGroup_unitri n).toSylow (not_dvd_index_unitri n)

lemma mem_sylowU {n : ℕ} {g : GL (Fin n) K} : g ∈ sylowU n K p ↔ g ∈ unitri n K := by
  unfold sylowU; exact IsPGroup.mem_toSylow _ _

lemma card_sylow (n : ℕ) (P : Sylow p (GL (Fin n) K)) :
    Nat.card P = Fintype.card K ^ (∑ i : Fin n, (i : ℕ)) := by
  rw [P.card_eq_multiplicity, ← (sylowU n K p).card_eq_multiplicity, ← card_unitri n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_sylowU)


/-! ### Block twist, `n ≥ 4` -/

/-- Matrices fixing `e₀` and fixing `e₁` modulo `e₀`. -/
def flagStab (m : ℕ) (K : Type*) [Field K] [Fintype K] : Subgroup (GL (Fin (m + 3)) K) :=
  let S : Submonoid (GL (Fin (m + 3)) K) :=
    { carrier := {g | (∀ i, g.1 i 0 = if i = 0 then 1 else 0) ∧
        ∀ i, i ≠ 0 → g.1 i 1 = if i = 1 then 1 else 0}
      one_mem' := ⟨fun i => by simp [Matrix.one_apply], fun i _ => by simp [Matrix.one_apply]⟩
      mul_mem' := by
        rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
        have e0 : ∀ i, (g * h).1 i 0 = g.1 i 0 := fun i => by
          rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
          · rw [h1]; simp
          · intro k _ hk; rw [h1]; simp [hk]
          · simp
        have e1 : ∀ i, (g * h).1 i 1 = g.1 i 0 * h.1 0 1 + g.1 i 1 := fun i => by
          rw [Units.val_mul, Matrix.mul_apply,
            Finset.sum_eq_add (0 : Fin (m + 3)) 1 (by simp) _ (by simp) (by simp)]
          · rw [h2 1 (by simp)]; simp
          · intro k _ hk; rw [h2 k hk.1]; simp [hk.2]
        refine ⟨fun i => by rw [e0, g1], fun i hi => ?_⟩
        rw [e1, g1, g2 i hi]; simp [hi] }
  { S with
    inv_mem' := by
      intro g hg
      have h : g⁻¹ = g ^ (orderOf g - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [mul_pow_sub_one (orderOf_pos g).ne', pow_orderOf_eq_one]
      show g⁻¹ ∈ S
      rw [h]; exact pow_mem hg _ }

lemma mem_flagStab {m : ℕ} {g : GL (Fin (m + 3)) K} : g ∈ flagStab m K ↔
    (∀ i, g.1 i 0 = if i = 0 then 1 else 0) ∧
      ∀ i, i ≠ 0 → g.1 i 1 = if i = 1 then 1 else 0 := Iff.rfl

/-- The entry `(0,1)`, a homomorphism on `flagStab`. -/
def corner (m : ℕ) (K : Type*) [Field K] [Fintype K] : flagStab m K →* Multiplicative K where
  toFun g := Multiplicative.ofAdd (g.1.1 0 1)
  map_one' := by simp
  map_mul' g h := by
    have h1 := mem_flagStab.1 h.2
    have g1 := mem_flagStab.1 g.2
    rw [← ofAdd_add]
    congr 1
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_add (0 : Fin (m + 3)) 1 (by simp) _ (by simp) (by simp)]
    · rw [h1.2 1 (by simp), g1.1 0]; simp [add_comm]
    · intro k _ hk; rw [h1.2 k hk.1]; simp [hk.2]

/-- The transvection `1 + E i j`. -/
def tv {n : ℕ} (i j : Fin n) (h : i ≠ j) : GL (Fin n) K :=
  GeneralLinearGroup.mkOfDetNeZero (transvection i j (1 : K))
    (by rw [det_transvection_of_ne _ _ h]; exact one_ne_zero)

omit [Fintype K] in
lemma tv_apply {n : ℕ} (i j : Fin n) (h : i ≠ j) (a b : Fin n) :
    (tv i j h : GL (Fin n) K).1 a b = (if a = b then 1 else 0) + if a = i ∧ b = j then 1 else 0 := by
  show transvection i j (1 : K) a b = _
  simp [transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]

lemma tv_mem {n : ℕ} (i j : Fin n) (h : i < j) : (tv i j h.ne : GL (Fin n) K) ∈ unitri n K := by
  refine mem_unitri.2 ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [tv_apply, ite_eq_right hab.ne', ite_eq_right, add_zero]
    rintro ⟨rfl, rfl⟩; exact lt_asymm h hab
  · rw [tv_apply, ite_eq_left rfl, ite_eq_right, add_zero]
    rintro ⟨rfl, h2⟩; exact h.ne h2

theorem hasTwist_of_four_le (m : ℕ) : HasTwist p (GL (Fin (m + 1 + 3)) K) := by
  have h01 : (0 : Fin (m + 1 + 3)) < 1 := by simp
  have v2 : ((2 : Fin (m + 1 + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)
  have v3 : ((3 : Fin (m + 1 + 3)) : ℕ) = 3 := Nat.mod_eq_of_lt (show 3 < m + 1 + 3 by omega)
  have v1 : ((1 : Fin (m + 1 + 3)) : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < m + 1 + 3 by omega)
  have v0 : ((0 : Fin (m + 1 + 3)) : ℕ) = 0 := rfl
  have h23 : (2 : Fin (m + 1 + 3)) < 3 := by rw [Fin.lt_def, v2, v3]; omega
  have n20 : (2 : Fin (m + 1 + 3)) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
  have n21 : (2 : Fin (m + 1 + 3)) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have n30 : (3 : Fin (m + 1 + 3)) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
  have n31 : (3 : Fin (m + 1 + 3)) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have hL : ∀ g ∈ unitri (m + 1 + 3) K, g ∈ flagStab (m + 1) K := by
    intro g hg
    obtain ⟨g1, g2⟩ := mem_unitri.1 hg
    refine mem_flagStab.2 ⟨fun i => ?_, fun i hi => ?_⟩
    · split_ifs with h
      · rw [h, g2]
      · exact g1 i 0 (Fin.pos_of_ne_zero h)
    · split_ifs with h
      · rw [h, g2]
      · refine g1 i 1 ?_
        have h0 : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext h')
        have h1 : (i : ℕ) ≠ 1 := fun h' => h (Fin.ext (h'.trans v1.symm))
        rw [Fin.lt_def, v1]; omega
  have hxL : (tv 3 2 h23.ne' : GL (Fin (m + 1 + 3)) K) ∈ flagStab (m + 1) K := by
    refine mem_flagStab.2 ⟨fun i => ?_, fun i _ => ?_⟩
    · rw [tv_apply]; simp [n20.symm]
    · rw [tv_apply]; simp [n21.symm]
  let x : flagStab (m + 1) K := ⟨tv 3 2 h23.ne', hxL⟩
  let t : flagStab (m + 1) K := ⟨tv 0 1 h01.ne, hL _ (tv_mem 0 1 h01)⟩
  let k : flagStab (m + 1) K := ⟨tv 2 3 h23.ne, hL _ (tv_mem 2 3 h23)⟩
  refine hasTwist_of_block (corner (m + 1) K) ?_ (sylowU (m + 1 + 3) K p)
    (fun g hg => hL g (mem_sylowU.1 hg)) x t k ?_ (mem_sylowU.2 (tv_mem 0 1 h01)) ?_
    (mem_sylowU.2 (tv_mem 2 3 h23)) ?_ ?_
  · intro s hs
    refine (orderOf_eq_prime ?_ hs).symm.dvd
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · show Multiplicative.ofAdd ((tv 3 2 h23.ne' : GL (Fin (m + 1 + 3)) K).1 0 1) = 1
    rw [tv_apply]; simp [n30.symm]
  · show Multiplicative.ofAdd ((tv 0 1 h01.ne : GL (Fin (m + 1 + 3)) K).1 0 1) ≠ 1
    rw [tv_apply]; simp
  · show Multiplicative.ofAdd ((tv 2 3 h23.ne : GL (Fin (m + 1 + 3)) K).1 0 1) = 1
    rw [tv_apply]; simp [n20.symm]
  · intro hy
    have hy' := (mem_unitri.1 (mem_sylowU.1 hy)).2 3
    have e : ((x * k * x⁻¹ : flagStab (m + 1) K) : GL (Fin (m + 1 + 3)) K) * tv 3 2 h23.ne' =
        tv 3 2 h23.ne' * tv 2 3 h23.ne := by
      show ((tv 3 2 h23.ne' * tv 2 3 h23.ne * (tv 3 2 h23.ne')⁻¹ : GL (Fin (m + 1 + 3)) K)) * _ = _
      rw [inv_mul_cancel_right]
    have e33 := congrArg (fun g : GL (Fin (m + 1 + 3)) K => g.1 3 3) e
    have l : (((x * k * x⁻¹ : flagStab (m + 1) K) : GL (Fin (m + 1 + 3)) K).1 *
        transvection 3 2 (1 : K) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) K) 3 3 = 1 := by
      rw [mul_transvection_apply_of_ne _ _ _ _ h23.ne', hy']
    have r : (transvection 3 2 (1 : K) * (tv 2 3 h23.ne : GL (Fin (m + 1 + 3)) K).1 :
        Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) K) 3 3 = 1 + 1 := by
      rw [transvection_mul_apply_same, tv_apply, tv_apply]; simp [h23.ne, h23.ne']
    have h2 : (1 : K) = 1 + 1 := l.symm.trans (e33.trans r)
    exact one_ne_zero (left_eq_add.1 h2)

/-! ### Scalar twist, `q ≥ 3` -/

theorem hasTwist_of_three_le (n : ℕ) (hn : 2 ≤ n) (hq : 3 ≤ Fintype.card K) :
    HasTwist p (GL (Fin n) K) := by
  classical
  have hpp : p.Prime := Fact.out
  have : Nontrivial Kˣ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_units]; omega
  obtain ⟨c, hc⟩ := exists_ne (1 : Kˣ)
  let s : Kˣ →* GL (Fin n) K := Units.map (Matrix.scalar (Fin n)).toMonoidHom
  have hs : ∀ d : Kˣ, (s d).1 = Matrix.scalar (Fin n) (d : K) := fun d => rfl
  refine hasTwist_of_central (s c) (fun g => ?_) (fun h => hc ?_)
    (Fintype.card K - 1) ?_ ?_ ?_
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, hs]
    exact (Matrix.scalar_commute (c : K) (fun r => mul_comm _ r) g.1).eq
  · have h1 := congrArg (fun g : GL (Fin n) K => g.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
    apply Units.ext
    simpa [hs] using h1
  · intro h
    have h1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ Fintype.card K) (p_dvd_q K p)).1 h
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
  · rw [← map_pow, ← Fintype.card_units, pow_card_eq_one, map_one]
  · refine dvd_trans ?_ (unitri n K).card_subgroup_dvd_card
    rw [card_unitri]
    refine dvd_pow (p_dvd_q K p) ?_
    have : (1 : ℕ) ≤ ∑ i : Fin n, (i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin n => (i : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨1, by omega⟩)
    omega

/-! ### Twists that no choice of scalars repairs, `n ≥ 3` -/

/-- Some choice of scalars `c g`, one for each member `g`, turns `F` into a double translate. -/
def Rescales (p : ℕ) {n : ℕ} (F : Finset (GL (Fin n) K)) : Prop :=
  ∃ (c : GL (Fin n) K → Kˣ) (P : Sylow p (GL (Fin n) K)) (a b : GL (Fin n) K),
    ∀ x : GL (Fin n) K, (∃ g ∈ F, x.1 = (c g : K) • g.1) ↔ ∃ u ∈ P, x = a * u * b

/-- Among the `p`-singular families, those of largest size are exactly those that a choice of
scalars turns into a double translate of a Sylow `p`-subgroup. -/
def ScalarSylowExtremal (p n : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ F : Finset (GL (Fin n) K), IsFamily p F → (IsExtremal p F ↔ Rescales p F)

/-- A `p`-singular family of Sylow size that no choice of scalars turns into a double translate. -/
def HasScalarTwist (p n : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ F : Finset (GL (Fin n) K), IsFamily p F ∧
    (∀ P : Sylow p (GL (Fin n) K), F.card = Nat.card P) ∧ ¬ Rescales p F

/-- Scalar matrices. -/
def sc (n : ℕ) (K : Type*) [Field K] : Kˣ →* GL (Fin n) K :=
  Units.map (Matrix.scalar (Fin n)).toMonoidHom

omit [Fintype K] in
lemma sc_val (n : ℕ) (d : Kˣ) : (sc n K d).1 = diagonal fun _ => (d : K) := rfl

omit [Fintype K] in
lemma sc_comm (n : ℕ) (d : Kˣ) (g : GL (Fin n) K) : sc n K d * g = g * sc n K d := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  exact (Matrix.scalar_commute (d : K) (fun r => mul_comm _ r) g.1).eq

omit [Fintype K] in
lemma sc_mul_val (n : ℕ) (d : Kˣ) (g : GL (Fin n) K) : (sc n K d * g).1 = (d : K) • g.1 := by
  rw [Units.val_mul, sc_val]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]

/-- The diagonal matrix with entry `c` in place `2` and `1` elsewhere. -/
def dg (m : ℕ) (c : Kˣ) : GL (Fin (m + 3)) K :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => if i = 2 then (c : K) else 1) (by
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    split_ifs
    · exact c.ne_zero
    · exact one_ne_zero)

omit [Fintype K] in
lemma dg_val (m : ℕ) (c : Kˣ) :
    (dg m c : GL (Fin (m + 3)) K).1 = diagonal fun i => if i = 2 then (c : K) else 1 := rfl

theorem hasScalarTwist_of_three_le (m : ℕ) (hq : 3 ≤ Fintype.card K) :
    HasScalarTwist p (m + 3) K := by
  classical
  have hpp : p.Prime := Fact.out
  have : Nontrivial Kˣ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_units]; omega
  obtain ⟨c, hc⟩ := exists_ne (1 : Kˣ)
  have v2 : ((2 : Fin (m + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < m + 3 by omega)
  have v1 : ((1 : Fin (m + 3)) : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < m + 3 by omega)
  have v0 : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
  have h01 : (0 : Fin (m + 3)) < 1 := by simp
  have n20 : (2 : Fin (m + 3)) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
  have n21 : (2 : Fin (m + 3)) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  have hL : ∀ g ∈ unitri (m + 3) K, g ∈ flagStab m K := by
    intro g hg
    obtain ⟨g1, g2⟩ := mem_unitri.1 hg
    refine mem_flagStab.2 ⟨fun i => ?_, fun i hi => ?_⟩
    · split_ifs with h
      · rw [h, g2]
      · exact g1 i 0 (Fin.pos_of_ne_zero h)
    · split_ifs with h
      · rw [h, g2]
      · refine g1 i 1 ?_
        have h0 : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext h')
        have h1 : (i : ℕ) ≠ 1 := fun h' => h (Fin.ext (h'.trans v1.symm))
        rw [Fin.lt_def, v1]; omega
  have hdL : (dg m c : GL (Fin (m + 3)) K) ∈ flagStab m K := by
    refine mem_flagStab.2 ⟨fun i => ?_, fun i _ => ?_⟩
    · rw [dg_val, diagonal_apply]
      by_cases h : i = 0
      · rw [h, ite_eq_left rfl, ite_eq_right n20.symm, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [dg_val, diagonal_apply]
      by_cases h : i = 1
      · rw [h, ite_eq_left rfl, ite_eq_right n21.symm, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h]
  let d : flagStab m K := ⟨dg m c, hdL⟩
  let t : flagStab m K := ⟨tv 0 1 h01.ne, hL _ (tv_mem 0 1 h01)⟩
  have htP : (t : GL (Fin (m + 3)) K) ∈ sylowU (m + 3) K p := mem_sylowU.2 (tv_mem 0 1 h01)
  have ht1 : corner m K t ≠ 1 := by
    show Multiplicative.ofAdd ((tv 0 1 h01.ne : GL (Fin (m + 3)) K).1 0 1) ≠ 1
    rw [tv_apply]; simp
  have hd1 : corner m K d = 1 := by
    show Multiplicative.ofAdd ((dg m c : GL (Fin (m + 3)) K).1 0 1) = 1
    exact congrArg Multiplicative.ofAdd (diagonal_apply_ne _ h01.ne)
  obtain ⟨F, hF, hcard, hF1, hF2⟩ := rightTwist_family (corner m K) (by
      intro s hs
      refine (orderOf_eq_prime ?_ hs).symm.dvd
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul])
    (sylowU (m + 3) K p) (fun g hg => hL g (mem_sylowU.1 hg)) d hd1
  have m1 : (1 : GL (Fin (m + 3)) K) ∈ F := hF1 1 (one_mem _) (map_one _)
  have m2 : tv 0 1 h01.ne * dg m c ∈ F := hF2 t htP ht1
  refine ⟨F, hF, fun P => by rw [hcard, card_sylow, card_sylow], ?_⟩
  rintro ⟨s, P, a, b, H⟩
  obtain ⟨u, hu, hu'⟩ := (H (sc _ K (s 1) * 1)).1 ⟨1, m1, sc_mul_val _ _ _⟩
  obtain ⟨v, hv, hv'⟩ := (H (sc _ K (s (tv 0 1 h01.ne * dg m c)) * (tv 0 1 h01.ne * dg m c))).1
    ⟨_, m2, sc_mul_val _ _ _⟩
  generalize s (tv 0 1 h01.ne * dg m c) = α at hv'
  generalize s 1 = β at hu'
  -- the quotient of the two rescaled members has `p`-power order
  obtain ⟨k, hk⟩ := P.isPGroup ⟨v * u⁻¹, mul_mem hv (inv_mem hu)⟩
  have hk' : (v * u⁻¹) ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨j, hj⟩ := (sylowU (m + 3) K p).isPGroup ⟨_, htP⟩
  have hj' : (tv 0 1 h01.ne : GL (Fin (m + 3)) K) ^ p ^ j = 1 := by
    simpa using congrArg Subtype.val hj
  have e1 : sc _ K (α * β⁻¹) * (tv 0 1 h01.ne * dg m c) = a * (v * u⁻¹) * a⁻¹ := by
    have h1 : a * (v * u⁻¹) * a⁻¹ = (a * v * b) * (a * u * b)⁻¹ := by group
    rw [h1, ← hv', ← hu', mul_one, ← map_inv, map_mul, mul_assoc, mul_assoc]
    exact congrArg _ (sc_comm _ _ _)
  have h6 : (sc _ K (α * β⁻¹) * (tv 0 1 h01.ne * dg m c)) ^ p ^ (k + j) = 1 := by
    rw [e1, pow_add, pow_mul, conj_pow, hk', mul_one, mul_inv_cancel, one_pow]
  have h8 : (tv 0 1 h01.ne : GL (Fin (m + 3)) K) ^ p ^ (k + j) = 1 := by
    rw [add_comm k j, pow_add, pow_mul, hj', one_pow]
  have hct : Commute (tv 0 1 h01.ne : GL (Fin (m + 3)) K) (dg m c) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, dg_val]
    ext i l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tv_apply]
    by_cases h : i = l
    · rw [h, mul_comm]
    · by_cases h2 : i = 0 ∧ l = 1
      · obtain ⟨rfl, rfl⟩ := h2
        rw [ite_eq_right n21.symm, ite_eq_right n20.symm, mul_comm]
      · rw [ite_eq_right h, ite_eq_right h2]; simp
  have hcs : Commute (sc (m + 3) K (α * β⁻¹)) (tv 0 1 h01.ne * dg m c) := sc_comm _ _ _
  rw [hcs.mul_pow, hct.mul_pow, h8, one_mul, ← map_pow] at h6
  have h10 : (sc (m + 3) K ((α * β⁻¹) ^ p ^ (k + j))).1 * ((dg m c) ^ p ^ (k + j)).1 = 1 := by
    rw [← Units.val_mul, h6, Units.val_one]
  rw [Units.val_pow_eq_pow_val, sc_val, dg_val, diagonal_pow, diagonal_mul_diagonal] at h10
  have E : ∀ i : Fin (m + 3), (((α * β⁻¹) ^ p ^ (k + j) : Kˣ) : K) *
      (if i = 2 then (c : K) else 1) ^ p ^ (k + j) = 1 := by
    intro i
    have := congrFun (congrFun h10 i) i
    rw [diagonal_apply_eq, one_apply_eq] at this
    exact this
  have E0 := E 0
  rw [ite_eq_right n20.symm, one_pow, mul_one] at E0
  have E2 := E 2
  rw [ite_eq_left rfl, E0, one_mul] at E2
  have h5 : c ^ p ^ (k + j) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, E2, Units.val_one])
  have h9 : c ^ (Fintype.card K - 1) = 1 := by rw [← Fintype.card_units, pow_card_eq_one]
  have hm : ¬ p ∣ Fintype.card K - 1 := by
    intro h
    have h1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ Fintype.card K) (p_dvd_q K p)).1 h
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
  have h7 : orderOf c ∣ 1 := by
    have hcop : Nat.Coprime (p ^ (k + j)) (Fintype.card K - 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).2 hm)
    rw [← hcop]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h5) (orderOf_dvd_of_pow_eq_one h9)
  exact hc (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h7))

omit [Fact p.Prime] [CharP K p] in
/-- Over the two-element field the only nonzero scalar is `1`. -/
lemma rescales_iff_of_two (hq : Fintype.card K = 2) {n : ℕ} (F : Finset (GL (Fin n) K)) :
    Rescales p F ↔ IsDoubleTranslate p F := by
  classical
  have hu : ∀ d : Kˣ, d = 1 := by
    have h1 : Fintype.card Kˣ = 1 := by rw [Fintype.card_units, hq]
    have := Fintype.card_le_one_iff_subsingleton.1 h1.le
    exact fun d => Subsingleton.elim _ _
  have key : ∀ (c : GL (Fin n) K → Kˣ) (x : GL (Fin n) K),
      (∃ g ∈ F, x.1 = (c g : K) • g.1) ↔ x ∈ F := by
    intro c x
    constructor
    · rintro ⟨g, hg, h⟩
      rw [hu (c g), Units.val_one, one_smul] at h
      rwa [Units.ext h]
    · intro hx
      exact ⟨x, hx, by rw [hu (c x), Units.val_one, one_smul]⟩
  constructor
  · rintro ⟨c, P, a, b, H⟩
    exact ⟨P, a, b, fun x => (key c x).symm.trans (H x)⟩
  · rintro ⟨P, a, b, H⟩
    exact ⟨fun _ => 1, P, a, b, fun x => (key _ x).trans (H x)⟩

omit [Fintype K] [Fact p.Prime] [CharP K p] in
/-- A double translate rescales to a double translate. -/
lemma IsDoubleTranslate.rescales {n : ℕ} {F : Finset (GL (Fin n) K)}
    (h : IsDoubleTranslate p F) : Rescales p F := by
  obtain ⟨P, a, b, H⟩ := h
  refine ⟨fun _ => 1, P, a, b, fun x => Iff.trans ?_ (H x)⟩
  constructor
  · rintro ⟨g, hg, h⟩
    rw [Units.val_one, one_smul] at h
    rwa [Units.ext h]
  · intro hx
    exact ⟨x, hx, by rw [Units.val_one, one_smul]⟩

omit [CharP K p] in
/-- Such a family refutes the version up to scalars, whatever the largest size is. -/
lemma HasScalarTwist.not_scalarSylowExtremal {n : ℕ} (h : HasScalarTwist p n K) :
    ¬ ScalarSylowExtremal p n K := by
  intro H
  obtain ⟨F, hF, hc, hn⟩ := h
  obtain ⟨P⟩ : Nonempty (Sylow p (GL (Fin n) K)) := inferInstance
  let E : Finset (GL (Fin n) K) := (Set.toFinite (P : Set (GL (Fin n) K))).toFinset
  have hE : ∀ x, x ∈ E ↔ ∃ u ∈ P, x = 1 * u * 1 := by intro x; simp [E]
  have hEr : Rescales p E := IsDoubleTranslate.rescales ⟨P, 1, 1, hE⟩
  have hex := (H E (translate_family P 1 1 E hE)).2 hEr
  have hcE := translate_card P 1 1 E hE
  exact hn ((H F hF).1 ⟨hF, fun F' h' => by rw [hc P, ← hcE]; exact hex.2 F' h'⟩)

end OAMD.SylowTwist


namespace OAMD.SylowTwist
open Matrix

/-- 3 by 3 matrices over the two-element field as nine bits (rows `abc`, `def`, `ghi`). -/
structure M3 where
  (a b c d e f g h i : Bool)
  deriving DecidableEq

namespace M3
def dot (a b c x y z : Bool) : Bool := xor (xor (a && x) (b && y)) (c && z)
def m2 (a b c d : Bool) : Bool := xor (a && d) (b && c)
def mul (x y : M3) : M3 :=
  ⟨dot x.a x.b x.c y.a y.d y.g, dot x.a x.b x.c y.b y.e y.h, dot x.a x.b x.c y.c y.f y.i,
   dot x.d x.e x.f y.a y.d y.g, dot x.d x.e x.f y.b y.e y.h, dot x.d x.e x.f y.c y.f y.i,
   dot x.g x.h x.i y.a y.d y.g, dot x.g x.h x.i y.b y.e y.h, dot x.g x.h x.i y.c y.f y.i⟩
/-- adjugate, which is the inverse when the determinant is 1 -/
def inv (x : M3) : M3 :=
  ⟨m2 x.e x.f x.h x.i, m2 x.b x.c x.h x.i, m2 x.b x.c x.e x.f,
   m2 x.d x.f x.g x.i, m2 x.a x.c x.g x.i, m2 x.a x.c x.d x.f,
   m2 x.d x.e x.g x.h, m2 x.a x.b x.g x.h, m2 x.a x.b x.d x.e⟩
def one : M3 := ⟨true, false, false, false, true, false, false, false, true⟩
def tr (x : M3) : Bool := xor (xor x.a x.e) x.i
def det (x : M3) : Bool := dot x.a x.b x.c (m2 x.e x.f x.h x.i) (m2 x.d x.f x.g x.i) (m2 x.d x.e x.g x.h)
/-- both quotients have trace 1 -/
def adj (x y : M3) : Bool := tr (mul x (inv y)) && tr (mul y (inv x))
def ofNat (n : ℕ) : M3 := ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4,
  n.testBit 5, n.testBit 6, n.testBit 7, n.testBit 8⟩

/-- a subgroup of order 21 -/
def H : List M3 := [244, 140, 380, 98, 346, 442, 470, 334, 286, 273, 425, 249, 485, 213, 117, 419,
  459, 171, 183, 303, 95].map ofNat
def cosets : List (List M3) :=
  [273, 84, 340, 212, 468, 116, 372, 500].map fun r => H.map fun h => mul h (ofNat r)

def fin (l : List M3) : Bool :=
  l.length == 8 && decide l.Nodup && l.all fun x => l.all fun y => l.contains (mul x y)

/-- choose one element from each remaining coset, pairwise adjacent -/
def search : List M3 → List (List M3) → Bool
  | ch, [] => fin ch
  | ch, C :: Cs => C.all fun g => !(ch.all fun c => adj g c) || search (g :: ch) Cs

set_option maxRecDepth 100000 in
lemma cover : ∀ a b c d e f g h i : Bool, det ⟨a, b, c, d, e, f, g, h, i⟩ = true →
    (cosets.any fun C => C.contains ⟨a, b, c, d, e, f, g, h, i⟩) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma indep : (cosets.all fun C => C.all fun x => C.all fun y => decide (x = y) || !adj x y) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma search_ok : search [one] cosets.tail = true := by decide +kernel

def sq (x : M3) : M3 := mul x x
def pow21 (x : M3) : M3 := mul (mul (sq (sq (sq (sq x)))) (sq (sq x))) x

set_option maxRecDepth 100000 in
lemma odd_order : ∀ a b c d e f g h i : Bool, det ⟨a, b, c, d, e, f, g, h, i⟩ = true →
    tr ⟨a, b, c, d, e, f, g, h, i⟩ = false → pow21 ⟨a, b, c, d, e, f, g, h, i⟩ = one := by
  decide +kernel


lemma sound (F : Finset M3) (hadj : ∀ x ∈ F, ∀ y ∈ F, adj x y = true) :
    ∀ (Cs : List (List M3)) (ch : List M3), (∀ x ∈ ch, x ∈ F) → (∀ C ∈ Cs, ∃ g ∈ F, g ∈ C) →
      search ch Cs = true → ∃ l, (∀ x ∈ l, x ∈ F) ∧ fin l = true := by
  intro Cs
  induction Cs with
  | nil => intro ch h1 _ h3; exact ⟨ch, h1, h3⟩
  | cons C Cs ih =>
    intro ch h1 h2 h3
    obtain ⟨g, hgF, hgC⟩ := h2 C (by simp)
    have h4 := (List.all_eq_true.1 h3) g hgC
    have h5 : (ch.all fun c => adj g c) = true :=
      List.all_eq_true.2 fun c hc => hadj g hgF c (h1 c hc)
    rw [h5] at h4
    refine ih (g :: ch) ?_ (fun C' hC' => h2 C' (by simp [hC'])) (by simpa using h4)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hgF
    · exact h1 x hx

/-- The combinatorial core. -/
theorem core (F : Finset M3) (hdet : ∀ x ∈ F, det x = true)
    (hadj : ∀ x ∈ F, ∀ y ∈ F, adj x y = true) :
    F.card ≤ 8 ∧ (one ∈ F → F.card = 8 → ∀ x ∈ F, ∀ y ∈ F, mul x y ∈ F) := by
  classical
  have hcov : ∀ x ∈ F, ∃ C ∈ cosets, x ∈ C := by
    intro x hx
    obtain ⟨a, b, c, d, e, f, g, h, i⟩ := x
    have := cover a b c d e f g h i (hdet _ hx)
    obtain ⟨C, hC, h1⟩ := List.any_eq_true.1 this
    exact ⟨C, hC, by simpa using h1⟩
  choose! κ hκ hκ' using hcov
  have hinj : Set.InjOn κ F := by
    intro x hx y hy hxy
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 indep _ (hκ x hx)) x
      (hκ' x hx)) y (by rw [hxy]; exact hκ' y hy)
    simpa [hadj x hx y hy] using h1
  have hmaps : Set.MapsTo κ F (cosets.toFinset : Set (List M3)) := fun x hx => by
    simpa using hκ x hx
  have hlen : cosets.toFinset.card ≤ 8 := (List.toFinset_card_le _).trans (by decide)
  refine ⟨(Finset.card_le_card_of_injOn κ hmaps hinj).trans hlen, fun h1 h8 => ?_⟩
  have himg : F.image κ = cosets.toFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => hmaps hx) ?_
    rw [Finset.card_image_of_injOn hinj, h8]; exact hlen
  have hsurj : ∀ C ∈ cosets, ∃ g ∈ F, g ∈ C := by
    intro C hC
    have : C ∈ F.image κ := by rw [himg]; simpa using hC
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 this
    exact ⟨g, hg, hκ' g hg⟩
  obtain ⟨l, hl, hf⟩ := sound F hadj cosets.tail [one] (by simpa using h1)
    (fun C hC => hsurj C (List.mem_of_mem_tail hC)) search_ok
  simp only [fin, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨hlen8, hnd⟩, hcl⟩ := hf
  have hlF : l.toFinset = F := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => hl x (List.mem_toFinset.1 hx)) ?_
    rw [List.toFinset_card_of_nodup hnd, hlen8, h8]
  intro x hx y hy
  rw [← hlF, List.mem_toFinset] at hx hy ⊢
  simpa using List.all_eq_true.1 (List.all_eq_true.1 hcl x hx) y hy

end M3
end OAMD.SylowTwist


/-! ### The two true cases with `n ≥ 2`: `q = 2`, `n = 2, 3` -/

namespace OAMD.SylowTwist
open Matrix

section Positive
variable {G : Type*} [Group G] {p : ℕ}

lemma IsFamily.map {H : Type*} [Group H] {F : Finset G} (hF : IsFamily p F) (e : G ≃* H) :
    IsFamily p (F.map e.toEquiv.toEmbedding) := by
  intro g hg h hh hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hh
  have h1 : (e.toEquiv.toEmbedding x) * (e.toEquiv.toEmbedding y)⁻¹ = e (x * y⁻¹) := by simp
  rw [h1, MulEquiv.orderOf_eq]
  exact hF x hx y hy fun h => hne (by rw [h])

/-- If families have at most `N = |P|` members and those of size `N` through `1` are closed under
multiplication, then the extremal families are the double translates. -/
theorem sylowExtremal_of_bound [Finite G] [Fact p.Prime] (N : ℕ)
    (hN : ∀ P : Sylow p G, Nat.card P = N)
    (hb : ∀ F : Finset G, IsFamily p F → F.card ≤ N)
    (hc : ∀ F : Finset G, IsFamily p F → 1 ∈ F → F.card = N → ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F) :
    SylowExtremal p G := by
  classical
  intro F
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    let E : Finset G := (Set.toFinite (P : Set G)).toFinset
    have hE : ∀ x : G, x ∈ E ↔ ∃ u ∈ P, x = 1 * u * 1 := by intro x; simp [E]
    have hcF : F.card = N := le_antisymm (hb F hF) (by
      rw [← hN P, ← translate_card P 1 1 E hE]; exact hmax E (translate_family P 1 1 E hE))
    have hpos : 0 < F.card := by rw [hcF, ← hN P]; exact Nat.card_pos
    obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
    let F1 : Finset G := F.map (Equiv.mulRight f⁻¹).toEmbedding
    have hm : ∀ x, x ∈ F1 ↔ x * f ∈ F := by
      intro x
      simp only [F1, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulRight]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro h; exact ⟨x * f, h, by simp⟩
    have hF1 : IsFamily p F1 := by
      intro g hg h hh hne
      have := hF _ ((hm g).1 hg) _ ((hm h).1 hh) fun h' => hne (mul_right_cancel h')
      simpa using this
    have h1 : (1 : G) ∈ F1 := (hm 1).2 (by simpa using hf)
    have hc1 : F1.card = N := by rw [Finset.card_map, hcF]
    have hcl := hc F1 hF1 h1 hc1
    let S : Submonoid G :=
      { carrier := {x | x ∈ F1}, one_mem' := h1, mul_mem' := fun {a b} ha hb => hcl a ha b hb }
    let Q : Subgroup G := { S with
      inv_mem' := by
        intro g hg
        have h : g⁻¹ = g ^ (orderOf g - 1) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [mul_pow_sub_one (orderOf_pos g).ne', pow_orderOf_eq_one]
        show g⁻¹ ∈ S
        rw [h]; exact pow_mem hg _ }
    have hQ : ∀ x, x ∈ Q ↔ x ∈ F1 := fun x => Iff.rfl
    have hcQ : Nat.card Q = p ^ (Nat.card G).factorization p := by
      rw [← P.card_eq_multiplicity, hN P, ← hc1]
      have : Nat.card Q = Nat.card {x // x ∈ F1} :=
        Nat.card_congr (Equiv.subtypeEquivRight hQ)
      rw [this]; simp
    refine ⟨Sylow.ofCard Q hcQ, 1, f, fun x => ?_⟩
    have hQ' : ∀ x, x ∈ Sylow.ofCard Q hcQ ↔ x ∈ F1 := fun x => Iff.rfl
    constructor
    · intro hx
      exact ⟨x * f⁻¹, (hQ' _).2 ((hm _).2 (by simpa using hx)), by simp⟩
    · rintro ⟨u, hu, rfl⟩
      simpa using (hm u).1 ((hQ' u).1 hu)
  · rintro ⟨P, a, b, hP⟩
    refine ⟨translate_family P a b F hP, fun F' hF' => ?_⟩
    rw [translate_card P a b F hP, hN P]
    exact hb F' hF'
end Positive

abbrev G3 := GL (Fin 3) (ZMod 2)
abbrev G2 := GL (Fin 2) (ZMod 2)

def bit (x : ZMod 2) : Bool := decide (x = 1)

lemma bit_dot : ∀ a b c x y z : ZMod 2,
    bit (a * x + b * y + c * z) = M3.dot (bit a) (bit b) (bit c) (bit x) (bit y) (bit z) := by
  decide

lemma bit_m2 : ∀ a b c d : ZMod 2, bit (a * d - b * c) = M3.m2 (bit a) (bit b) (bit c) (bit d) := by
  decide

lemma bit_neg : ∀ a : ZMod 2, bit (-a) = bit a := by decide

lemma bit_inj : ∀ a b : ZMod 2, bit a = bit b → a = b := by decide

def code (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : M3 :=
  ⟨bit (A 0 0), bit (A 0 1), bit (A 0 2), bit (A 1 0), bit (A 1 1), bit (A 1 2),
   bit (A 2 0), bit (A 2 1), bit (A 2 2)⟩

lemma code_inj {A B : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : code A = code B) : A = B := by
  simp only [code, M3.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> apply bit_inj <;> assumption

lemma code_mul (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    code (A * B) = M3.mul (code A) (code B) := by
  simp only [code, M3.mul, Matrix.mul_apply, Fin.sum_univ_three, bit_dot]

lemma code_one : code 1 = M3.one := by decide

lemma det_one (g : G3) : g.1.det = 1 := by
  have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h _ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma bit_det : ∀ a b c d e f x y z : ZMod 2,
    bit (a * e * z - a * f * y - b * d * z + b * f * x + c * d * y - c * e * x) =
      M3.det ⟨bit a, bit b, bit c, bit d, bit e, bit f, bit x, bit y, bit z⟩ := by
  decide +kernel

lemma code_det (g : G3) : M3.det (code g.1) = true := by
  have h : bit g.1.det = true := by rw [det_one]; decide
  rw [Matrix.det_fin_three, bit_det] at h
  exact h

lemma bit_adj : ∀ a b c d e f x y z : ZMod 2,
    code (!![a, b, c; d, e, f; x, y, z] : Matrix (Fin 3) (Fin 3) (ZMod 2)).adjugate =
      M3.inv ⟨bit a, bit b, bit c, bit d, bit e, bit f, bit x, bit y, bit z⟩ := by
  intro a b c d e f x y z
  rw [Matrix.adjugate_fin_three]
  revert a b c d e f x y z
  decide +kernel

lemma code_inv (g : G3) : code (g⁻¹).1 = M3.inv (code g.1) := by
  have h : (g⁻¹).1 = g.1.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, det_one]; simp
  rw [h]
  conv_lhs => rw [Matrix.eta_fin_three g.1]
  exact bit_adj _ _ _ _ _ _ _ _ _

lemma trace_of_even (g : G3) (h : 2 ∣ orderOf g) : M3.tr (code g.1) = true := by
  by_contra htr
  have htr' : M3.tr (code g.1) = false := by simpa using htr
  have h1 : M3.pow21 (code g.1) = M3.one := M3.odd_order _ _ _ _ _ _ _ _ _ (code_det g) htr'
  have h2 : code (g ^ 21).1 = M3.one := by
    rw [← h1]
    have e : g ^ 21 = ((((g * g) * (g * g)) * ((g * g) * (g * g))) *
        (((g * g) * (g * g)) * ((g * g) * (g * g)))) * ((g * g) * (g * g)) * g := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e]
    simp only [Units.val_mul, code_mul, M3.pow21, M3.sq]
  have h3 : g ^ 21 = 1 := Units.ext (code_inj (by rw [h2, Units.val_one, code_one]))
  have h4 := h.trans (orderOf_dvd_of_pow_eq_one h3)
  omega

theorem bound3 (F : Finset G3) (hF : IsFamily 2 F) :
    F.card ≤ 8 ∧ (1 ∈ F → F.card = 8 → ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F) := by
  classical
  let c : G3 → M3 := fun g => code g.1
  have hc : Function.Injective c := fun g h e => Units.ext (code_inj e)
  have htr : ∀ g ∈ F, ∀ h ∈ F, M3.tr (M3.mul (c g) (M3.inv (c h))) = true := by
    intro g hg h hh
    have e : M3.mul (c g) (M3.inv (c h)) = code (g * h⁻¹).1 := by
      rw [Units.val_mul, code_mul, code_inv]
    rw [e]
    by_cases hgh : g = h
    · rw [hgh, mul_inv_cancel, Units.val_one, code_one]; decide
    · exact trace_of_even _ (hF g hg h hh hgh)
  obtain ⟨h1, h2⟩ := M3.core (F.image c)
    (by intro x hx; obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx; exact code_det g)
    (by
      intro x hx y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hy
      simp [M3.adj, htr g hg h hh, htr h hh g hg])
  rw [Finset.card_image_of_injective _ hc] at h1 h2
  refine ⟨h1, fun h3 h4 x hx y hy => ?_⟩
  have h5 := h2 (Finset.mem_image.2 ⟨1, h3, code_one⟩) h4 (c x) (Finset.mem_image_of_mem c hx)
    (c y) (Finset.mem_image_of_mem c hy)
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h5
  have h6 : z = x * y := hc (by rw [hz', ← code_mul]; rfl)
  rwa [← h6]

lemma two_cases : ∀ a b c d : ZMod 2, a * d - b * c ≠ 0 →
    (!![a, b; c, d] * !![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 ∨
    (!![a, b; c, d] * !![a, b; c, d] * !![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
  decide

lemma two_cases' : ∀ a b c d a' b' c' d' : ZMod 2,
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 →
    (!![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 →
    (!![a, b; c, d] * !![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 →
    (!![a', b'; c', d'] * !![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 →
    (!![a, b; c, d] * !![a', b'; c', d'] * (!![a, b; c, d] * !![a', b'; c', d']) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 →
    (!![a, b; c, d] * !![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
  decide +kernel

lemma sq_of_even (g : G2) (h : 2 ∣ orderOf g) : g * g = 1 ∧ g ≠ 1 := by
  constructor
  · have hd := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [Matrix.det_fin_two] at hd
    have h1 := two_cases _ _ _ _ hd
    rw [← Matrix.eta_fin_two g.1] at h1
    rcases h1 with h1 | h1
    · exact Units.ext h1
    · exfalso
      have h3 : g ^ 3 = 1 := by
        have : g * g * g = 1 := Units.ext h1
        rw [← this]; simp only [pow_succ, pow_zero, one_mul]
      have h4 := h.trans (orderOf_dvd_of_pow_eq_one h3)
      omega
  · rintro rfl
    rw [orderOf_one] at h; omega

theorem bound2 (F : Finset G2) (hF : IsFamily 2 F) :
    F.card ≤ 2 ∧ (1 ∈ F → F.card = 2 → ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F) := by
  have key : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a ≠ b → a ≠ c → b ≠ c → False := by
    intro a ha b hb c hc hab hac hbc
    obtain ⟨h1, h1'⟩ := sq_of_even _ (hF a ha b hb hab)
    obtain ⟨h2, h2'⟩ := sq_of_even _ (hF b hb c hc hbc)
    obtain ⟨h3, h3'⟩ := sq_of_even _ (hF a ha c hc hac)
    have e : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
    rw [e] at h3 h3'
    generalize a * b⁻¹ = x at *
    generalize b * c⁻¹ = y at *
    have H := two_cases' (x.1 0 0) (x.1 0 1) (x.1 1 0) (x.1 1 1)
      (y.1 0 0) (y.1 0 1) (y.1 1 0) (y.1 1 1)
    rw [← Matrix.eta_fin_two x.1, ← Matrix.eta_fin_two y.1] at H
    exact h3' (Units.ext (H (fun h => h1' (Units.ext h)) (fun h => h2' (Units.ext h))
      (congrArg Units.val h1) (congrArg Units.val h2) (congrArg Units.val h3)))
  constructor
  · by_contra h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
    exact key a ha b hb c hc hab hac hbc
  · intro h1 _ x hx y hy
    by_cases hx1 : x = 1
    · rwa [hx1, one_mul]
    by_cases hy1 : y = 1
    · rwa [hy1, mul_one]
    by_cases hxy : x = y
    · have := (sq_of_even _ (hF x hx 1 h1 hx1)).1
      rw [inv_one, mul_one] at this
      rwa [← hxy, this]
    · exact (key 1 h1 x hx y hy (Ne.symm hx1) (Ne.symm hy1) hxy).elim

section Headline
variable {K : Type*} [Field K] [Fintype K]

/-- Transport along an isomorphism with `GL n (ZMod 2)`. -/
lemma sylowExtremal_two (n N : ℕ) [CharP K 2] (hq : Fintype.card K = 2)
    (hN : 2 ^ (∑ i : Fin n, (i : ℕ)) = N)
    (hb : ∀ F : Finset (GL (Fin n) (ZMod 2)), IsFamily 2 F →
      F.card ≤ N ∧ (1 ∈ F → F.card = N → ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F)) :
    SylowExtremal 2 (GL (Fin n) K) := by
  classical
  let r : K ≃+* ZMod 2 := (ZMod.ringEquivOfPrime K Nat.prime_two hq).symm
  let e : GL (Fin n) K ≃* GL (Fin n) (ZMod 2) := Units.mapEquiv r.mapMatrix.toMulEquiv
  refine sylowExtremal_of_bound N (fun P => by rw [card_sylow n P, hq, hN]) ?_ ?_
  · intro F hF
    have := (hb _ (hF.map e)).1
    rwa [Finset.card_map] at this
  · intro F hF h1 hc x hx y hy
    have h2 := (hb _ (hF.map e)).2 (Finset.mem_map.2 ⟨1, h1, map_one e⟩)
      (by rw [Finset.card_map, hc]) (e x) (Finset.mem_map.2 ⟨x, hx, rfl⟩)
      (e y) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    obtain ⟨z, hz, hz'⟩ := Finset.mem_map.1 h2
    have : z = x * y := e.injective (by rw [map_mul]; exact hz')
    rwa [← this]

/-- For `n ≥ 2`, except `|K| = 2`, `n ≤ 3`, there is a `p`-singular family of Sylow size which is
not a double translate of a Sylow `p`-subgroup. -/
theorem hasTwist_GL (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 2 ≤ n)
    (h : ¬ (Fintype.card K = 2 ∧ n ≤ 3)) : HasTwist p (GL (Fin n) K) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases h2 : Fintype.card K = 2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 3 := ⟨n - 4, by omega⟩
    exact hasTwist_of_four_le m
  · exact hasTwist_of_three_le n hn (by omega)

/-- **Main theorem.** For a finite field `K` of characteristic `p` and `n ≥ 2`, the extremal
`p`-singular families of `GL n K` are exactly the double translates of its Sylow `p`-subgroups
if and only if `|K| = 2` and `n ≤ 3`. -/
theorem sylowExtremal_GL_iff (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 2 ≤ n) :
    SylowExtremal p (GL (Fin n) K) ↔ Fintype.card K = 2 ∧ n ≤ 3 := by
  constructor
  · intro H
    by_contra h
    exact (hasTwist_GL p n hn h).not_sylowExtremal H
  · rintro ⟨h2, h3⟩
    have hp : p = 2 := by
      have := p_dvd_q K p
      rw [h2] at this
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this
    subst hp
    obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · exact sylowExtremal_two 2 2 h2 (by decide) bound2
    · exact sylowExtremal_two 3 8 h2 (by decide) bound3

/-- For `n ≥ 3`, except `|K| = 2`, `n = 3`, there is a `p`-singular family of Sylow size that no
choice of scalars turns into a double translate. -/
theorem hasScalarTwist_GL (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 3 ≤ n)
    (h : ¬ (Fintype.card K = 2 ∧ n = 3)) : HasScalarTwist p n K := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases h2 : Fintype.card K = 2
  · obtain ⟨F, hF, hc, hd⟩ :=
      hasTwist_GL (K := K) p n (by omega) (fun h' => h ⟨h2, by omega⟩)
    exact ⟨F, hF, hc, fun hr => hd ((rescales_iff_of_two h2 F).1 hr)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact hasScalarTwist_of_three_le m (by omega)

/-- For `n ≥ 3` the version up to scalars is true if and only if `|K| = 2` and `n = 3`. -/
theorem scalarSylowExtremal_GL_iff (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 3 ≤ n) :
    ScalarSylowExtremal p n K ↔ Fintype.card K = 2 ∧ n = 3 := by
  constructor
  · intro H
    by_contra h
    exact (hasScalarTwist_GL p n hn h).not_scalarSylowExtremal H
  · rintro ⟨h2, h3⟩ F _
    rw [rescales_iff_of_two h2 F]
    exact (sylowExtremal_GL_iff p n (by omega)).2 ⟨h2, by omega⟩ F

end Headline

end OAMD.SylowTwist

namespace OAMD.SylowTwist

/-! ### Symmetric groups, `p = 2`, `n ≥ 5` -/

section Symm
open Equiv Equiv.Perm

lemma conj_mul_split {G : Type*} [Group G] (x g h : G) :
    x * (g * h) * x⁻¹ = (x * g * x⁻¹) * (x * h * x⁻¹) := by group

section Swaps
variable {α : Type*} [DecidableEq α] {a b c d e : α}

lemma swap_conj (s : Perm α) (x y : α) : s * swap x y * s⁻¹ = swap (s x) (s y) :=
  (swap_apply_apply s x y).symm

lemma swap_disjoint_comm (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swap a b * swap c d = swap c d * swap a b := by
  have h := swap_conj (swap a b) c d
  rw [swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne had.symm hbd.symm] at h
  exact mul_inv_eq_iff_eq_mul.1 h

lemma swap_pair_sq (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (swap a b * swap c d) * (swap a b * swap c d) = 1 := by
  calc (swap a b * swap c d) * (swap a b * swap c d)
      = (swap a b * swap c d) * (swap c d * swap a b) := by
        rw [← swap_disjoint_comm hac had hbc hbd]
    _ = 1 := by
        rw [mul_assoc, ← mul_assoc (swap c d), swap_mul_self, one_mul, swap_mul_self]

lemma conj_id (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) :
    (swap a b * swap c d) * ((swap d e * swap a b) * (swap a b * swap c d) * (swap d e * swap a b)⁻¹)
      = swap c d * swap c e := by
  have xa : (swap d e * swap a b) a = b := by
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hbd hbe]
  have xb : (swap d e * swap a b) b = a := by
    rw [Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne had hae]
  have xc : (swap d e * swap a b) c = c := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne hcd hce]
  have xd : (swap d e * swap a b) d = e := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne had.symm hbd.symm, swap_apply_left]
  rw [conj_mul_split, swap_conj, swap_conj, xa, xb, xc, xd, swap_comm b a,
    swap_disjoint_comm hac had hbc hbd, mul_assoc, ← mul_assoc (swap a b), swap_mul_self, one_mul]

lemma cube_id (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : (swap c d * swap c e) ^ 3 = 1 := by
  have h1 : swap c d * swap c e * swap c d = swap d e := by
    have h := swap_conj (swap c d) c e
    rwa [swap_apply_left, swap_apply_of_ne_of_ne hce.symm hde.symm, swap_inv] at h
  have h2 : swap c e * swap c d * swap c e = swap e d := by
    have h := swap_conj (swap c e) c d
    rwa [swap_apply_left, swap_apply_of_ne_of_ne hcd.symm hde, swap_inv] at h
  calc (swap c d * swap c e) ^ 3
      = (swap c d * swap c e * swap c d) * (swap c e * swap c d * swap c e) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := by rw [h1, h2, swap_comm e d, swap_mul_self]

end Swaps

/-- For `n ≥ 5` the symmetric group has a `2`-singular family of Sylow size which is not a double
translate of a Sylow `2`-subgroup. -/
theorem hasTwist_perm (m : ℕ) : HasTwist 2 (Perm (Fin (m + 5))) := by
  have hne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → (Fin.ofNat (m + 5) i) ≠ (Fin.ofNat (m + 5) j) := by
    intro i j hi hj hij h
    have := congrArg Fin.val h
    change i % (m + 5) = j % (m + 5) at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hij this
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ :
      ∃ a b c d e : Fin (m + 5), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e :=
    ⟨Fin.ofNat _ 0, Fin.ofNat _ 1, Fin.ofNat _ 2, Fin.ofNat _ 3, Fin.ofNat _ 4,
      hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega)⟩
  have hpow : ∀ g : Perm (Fin (m + 5)), g * g = 1 → IsPGroup 2 (Subgroup.zpowers g) := by
    intro g hg
    have h1 : orderOf g ∣ 2 ^ 1 := orderOf_dvd_of_pow_eq_one (by simpa [pow_two] using hg)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
  have hk2 : (swap a b * swap c d) * (swap a b * swap c d) = 1 := swap_pair_sq hac had hbc hbd
  obtain ⟨P, hP⟩ := (hpow _ hk2).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (hpow (swap a b) (swap_mul_self a b)).exists_le_sylow
  have hkP : swap a b * swap c d ∈ P := hP (Subgroup.mem_zpowers _)
  have hsQ : swap a b ∈ Q := hQ (Subgroup.mem_zpowers _)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm (Fin (m + 5))) Q P
  have htP : g * swap a b * g⁻¹ ∈ P := by
    rw [← hg]
    change _ ∈ ((g • Q : Sylow 2 (Perm (Fin (m + 5)))) : Subgroup (Perm (Fin (m + 5))))
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have : (MulAut.conj g)⁻¹ • (g * swap a b * g⁻¹) = swap a b := by
      simp [MulAut.smul_def, mul_assoc]
    rw [this]; exact hsQ
  let ψ : (⊤ : Subgroup (Perm (Fin (m + 5)))) →* ℤˣ := sign.comp (Subgroup.subtype ⊤)
  refine hasTwist_of_block ψ ?_ P (fun _ _ => Subgroup.mem_top _)
    ⟨swap d e * swap a b, Subgroup.mem_top _⟩ ⟨g * swap a b * g⁻¹, Subgroup.mem_top _⟩
    ⟨swap a b * swap c d, Subgroup.mem_top _⟩ ?_ htP ?_ hkP ?_ ?_
  · intro s hs
    exact (orderOf_eq_prime (Int.units_sq s) hs).symm.dvd
  · show sign (swap d e * swap a b) = 1
    simp [sign_swap hab, sign_swap hde]
  · show sign (g * swap a b * g⁻¹) ≠ 1
    have : sign (g * swap a b * g⁻¹) = -1 := by
      rw [map_mul, map_mul, map_inv, sign_swap hab, mul_comm (sign g), mul_inv_cancel_right]
    rw [this]; decide
  · show sign (swap a b * swap c d) = 1
    simp [sign_swap hab, sign_swap hcd]
  · intro hy
    have h1 : swap c d * swap c e ∈ P := by
      rw [← conj_id hac had hae hbc hbd hbe hcd hce]
      exact mul_mem hkP hy
    have h2 : swap c d * swap c e ≠ 1 := by
      intro h
      have h3 := congrArg (fun f : Perm (Fin (m + 5)) => f e) h
      simp only [Perm.mul_apply, swap_apply_right, swap_apply_left, Perm.one_apply] at h3
      exact hde h3
    have h3 := (dvd_orderOf_of_mem_sylow P h1 h2).trans
      (orderOf_dvd_of_pow_eq_one (cube_id hcd hce hde))
    omega

end Symm

end OAMD.SylowTwist
