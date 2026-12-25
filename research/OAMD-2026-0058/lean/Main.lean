import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A Davenport-constant upper bound for the Erdős–Burgess constant of finite commutative rings

For a finite commutative ring `R` with maximal ideals `M` and Wang's indices
`Ind M` (least `k` with `M ^ k = M ^ (k + 1)`), we prove:

* `ring_hasIdemSub_ind` (Theorem A): if every sequence of length `ℓ` over
  `Rˣ × ∏_M C_{Ind M}` has a nonempty product-one subsequence, then every sequence of length `ℓ`
  over `R` has a nonempty subsequence with idempotent product. So `I(R) ≤ D(Rˣ ⊕ ⊕_M C_{Ind M})`.
* `exists_free_seq` (Wang's lower bound): from `L0` units without nonempty product-one
  subsequence, a sequence of length `L0 + ∑_M (Ind M - 1)` over `R` without nonempty idempotent
  subproduct.
* `corollaryB`: the equality case.
* `zmod_hasIdemSub`, `hasIdemSub_of_hasOneSub`: the product form for `ℤ/nℤ` and for products of rings.

The unit part of `x` is `x * e + (1 - e)` for an idempotent power `e = x ^ N`, `N ≥ 1`; the counter
records membership in each maximal ideal.
-/

open Finset

namespace EBLift

def HasIdemSub {M : Type*} [CommMonoid M] {ℓ : ℕ} (t : Fin ℓ → M) : Prop :=
  ∃ s : Finset (Fin ℓ), s.Nonempty ∧ IsIdempotentElem (∏ a ∈ s, t a)

def HasOneSub {G : Type*} [CommMonoid G] {ℓ : ℕ} (u : Fin ℓ → G) : Prop :=
  ∃ s : Finset (Fin ℓ), s.Nonempty ∧ ∏ a ∈ s, u a = 1

section General

/-- In a finite monoid every element has an idempotent positive power. -/
theorem exists_idem_pow {A : Type*} [Monoid A] [Finite A] (x : A) :
    ∃ n, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  have key : ∀ a b : ℕ, a < b → x ^ a = x ^ b → ∃ n, 0 < n ∧ IsIdempotentElem (x ^ n) := by
    intro a b hlt h
    have hp0 : 0 < b - a := by omega
    have shift : ∀ m, a ≤ m → x ^ (m + (b - a)) = x ^ m := by
      intro m hm
      have e1 : m + (b - a) = b + (m - a) := by omega
      have e2 : m = a + (m - a) := by omega
      rw [e1, pow_add, ← h, ← pow_add, ← e2]
    have shiftq : ∀ q m, a ≤ m → x ^ (m + (b - a) * q) = x ^ m := by
      intro q
      induction q with
      | zero => intro m _; simp
      | succ q ih =>
        intro m hm
        rw [show m + (b - a) * (q + 1) = (m + (b - a) * q) + (b - a) by ring,
          shift _ (by omega), ih m hm]
    have hle : a + 1 ≤ (b - a) * (a + 1) := Nat.le_mul_of_pos_left _ hp0
    refine ⟨(b - a) * (a + 1), by positivity, ?_⟩
    show x ^ ((b - a) * (a + 1)) * x ^ ((b - a) * (a + 1)) = x ^ ((b - a) * (a + 1))
    rw [← pow_add]
    exact shiftq (a + 1) _ (by omega)
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => x ^ m)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt h
  · exact key b a hlt h.symm

variable {R : Type*} [CommRing R] [Finite R]

/-- A positive exponent `n` with `x ^ n` idempotent. -/
noncomputable def idemExp (x : R) : ℕ := (exists_idem_pow x).choose

theorem idemExp_pos (x : R) : 0 < idemExp x := (exists_idem_pow x).choose_spec.1

theorem idem_idemExp (x : R) : IsIdempotentElem (x ^ idemExp x) :=
  (exists_idem_pow x).choose_spec.2

/-- The unit part of `x`: with `e = x ^ n` idempotent, `x * e + (1 - e)` is a unit. -/
noncomputable def gUnit (x : R) : Rˣ where
  val := x * x ^ idemExp x + (1 - x ^ idemExp x)
  inv := x ^ (idemExp x - 1) * x ^ idemExp x + (1 - x ^ idemExp x)
  val_inv := by
    have he : x ^ idemExp x * x ^ idemExp x = x ^ idemExp x := idem_idemExp x
    have hx : x * x ^ (idemExp x - 1) = x ^ idemExp x := by
      rw [← pow_succ', Nat.sub_add_cancel (idemExp_pos x)]
    linear_combination (x ^ idemExp x) ^ 2 * hx
      + (x ^ idemExp x + 2 - x - x ^ (idemExp x - 1)) * he
  inv_val := by
    have he : x ^ idemExp x * x ^ idemExp x = x ^ idemExp x := idem_idemExp x
    have hx : x * x ^ (idemExp x - 1) = x ^ idemExp x := by
      rw [← pow_succ', Nat.sub_add_cancel (idemExp_pos x)]
    linear_combination (x ^ idemExp x) ^ 2 * hx
      + (x ^ idemExp x + 2 - x - x ^ (idemExp x - 1)) * he

/-- Outside a maximal ideal `M`, the unit part agrees with `x` modulo every power of `M`. -/
theorem gUnit_sub_mem (M : Ideal R) [M.IsMaximal] (x : R) (hx : x ∉ M) (j : ℕ) :
    (gUnit x : R) - x ∈ M ^ j := by
  set e := x ^ idemExp x with he_def
  have he : IsIdempotentElem e := idem_idemExp x
  have heM : e ∉ M := fun h => hx ((Ideal.IsMaximal.isPrime inferInstance).mem_of_pow_mem _ h)
  have h1e : 1 - e ∈ M := by
    have h0 : e * (1 - e) ∈ M := by
      have : e * (1 - e) = 0 := by
        have h2 : e * e = e := he
        rw [mul_sub, mul_one, h2, sub_self]
      rw [this]; exact M.zero_mem
    rcases (Ideal.IsMaximal.isPrime inferInstance).mem_or_mem h0 with h | h
    · exact absurd h heM
    · exact h
  have hpow : 1 - e ∈ M ^ j := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj]
    · have : (1 - e) ^ j = 1 - e := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
        simpa using he.one_sub.pow_succ_eq (i)
      rw [← this]; exact Ideal.pow_mem_pow h1e j
  have : (gUnit x : R) - x = (1 - e) * (1 - x) := by
    show x * e + (1 - e) - x = (1 - e) * (1 - x); ring
  rw [this]; exact Ideal.mul_mem_right _ _ hpow

section RingA

variable {R : Type*} [CommRing R] [Finite R]

open Classical in
/-- The counter part of the lift: `1 ∈ ZMod (k M)` if `x ∈ M`, else `0`. -/
noncomputable def ctr (k : MaximalSpectrum R → ℕ) (x : R) :
    ∀ M : MaximalSpectrum R, Multiplicative (ZMod (k M)) :=
  fun M => if x ∈ M.asIdeal then Multiplicative.ofAdd 1 else 1

/-- The counter lift `R → Rˣ × ∏_M C_{k M}`. -/
noncomputable def liftR (k : MaximalSpectrum R → ℕ) (x : R) :
    Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (k M))) :=
  (gUnit x, ctr k x)

/-- One maximal ideal: if the unit parts and the `M`-counters multiply to one, then the product
`P` satisfies `P - P * P ∈ M ^ k M`. -/
theorem coord_mem (k : MaximalSpectrum R → ℕ) (M : MaximalSpectrum R) {α : Type*}
    (s : Finset α) (f : α → R)
    (hU : ∏ a ∈ s, gUnit (f a) = 1) (hC : ∏ a ∈ s, ctr k (f a) M = 1) :
    ∏ a ∈ s, f a - (∏ a ∈ s, f a) * (∏ a ∈ s, f a) ∈ M.asIdeal ^ k M := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = s.filter (fun a => f a ∈ M.asIdeal) := ⟨_, rfl⟩
  have hC' : (N.card : ZMod (k M)) = 0 := by
    have : ∏ a ∈ s, ctr k (f a) M
        = Multiplicative.ofAdd ((N.card : ℕ) • (1 : ZMod (k M))) := by
      unfold ctr
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ofAdd_nsmul, hN]
    rw [this] at hC
    have h2 : ((N.card : ℕ) • (1 : ZMod (k M))) = 0 := by
      have := congrArg Multiplicative.toAdd hC
      simpa using this
    simpa using h2
  have hdvd : k M ∣ N.card := (CharP.cast_eq_zero_iff (ZMod (k M)) (k M) N.card).mp hC'
  rw [show ∏ a ∈ s, f a - (∏ a ∈ s, f a) * (∏ a ∈ s, f a)
      = (∏ a ∈ s, f a) * (1 - ∏ a ∈ s, f a) by ring]
  by_cases hNe : N = ∅
  · have hall : ∀ a ∈ s, f a ∉ M.asIdeal := by
      intro a ha hna
      have : a ∈ N := by rw [hN, Finset.mem_filter]; exact ⟨ha, hna⟩
      rw [hNe] at this
      exact absurd this (Finset.notMem_empty a)
    have hq : Ideal.Quotient.mk (M.asIdeal ^ k M) (∏ a ∈ s, f a)
        = Ideal.Quotient.mk (M.asIdeal ^ k M) 1 := by
      have : Ideal.Quotient.mk (M.asIdeal ^ k M) (∏ a ∈ s, f a)
          = Ideal.Quotient.mk (M.asIdeal ^ k M) (∏ a ∈ s, (gUnit (f a) : R)) := by
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl (fun a ha => ?_)
        rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]
        exact gUnit_sub_mem M.asIdeal (f a) (hall a ha) (k M)
      rw [this, ← Units.coe_prod, hU, Units.val_one]
    have h1 : 1 - ∏ a ∈ s, f a ∈ M.asIdeal ^ k M := by
      have := (Ideal.Quotient.eq).1 hq
      rw [← neg_mem_iff, neg_sub]; exact this
    exact Ideal.mul_mem_left _ _ h1
  · have hpos : 0 < N.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hNe)
    have hkle : k M ≤ N.card := Nat.le_of_dvd hpos hdvd
    have hNprod : ∏ a ∈ N, f a ∈ M.asIdeal ^ k M := by
      have : ∏ a ∈ N, f a ∈ ∏ a ∈ N, M.asIdeal :=
        Ideal.prod_mem_prod (fun a ha => by rw [hN] at ha; exact (Finset.mem_filter.mp ha).2)
      rw [Finset.prod_const] at this
      exact Ideal.pow_le_pow_right hkle this
    have hsplit : ∏ a ∈ s, f a
        = (∏ a ∈ N, f a) * ∏ a ∈ s.filter (fun a => ¬ f a ∈ M.asIdeal), f a := by
      rw [hN]; exact (Finset.prod_filter_mul_prod_filter_not s (fun a => f a ∈ M.asIdeal) f).symm
    rw [hsplit]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hNprod)

instance finite_maximalSpectrum : Finite (MaximalSpectrum R) :=
  Finite.of_injective (fun M : MaximalSpectrum R => (M.asIdeal : Set R))
    (fun a b h => MaximalSpectrum.ext (SetLike.coe_injective h))

omit [Finite R] in
theorem pow_add_eq (I : Ideal R) (k : ℕ) (hk : I ^ k = I ^ (k + 1)) :
    ∀ j, I ^ (k + j) = I ^ k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, ← hk]

/-- In a finite commutative ring, if `M ^ k M = M ^ (k M + 1)` for every maximal ideal `M`, then
the only element of every `M ^ k M` is `0`. -/
theorem eq_zero_of_mem_pow_all (k : MaximalSpectrum R → ℕ)
    (hk : ∀ M : MaximalSpectrum R, M.asIdeal ^ k M = M.asIdeal ^ (k M + 1))
    (z : R) (hz : ∀ M : MaximalSpectrum R, z ∈ M.asIdeal ^ k M) : z = 0 := by
  classical
  let _ := Fintype.ofFinite (MaximalSpectrum R)
  have hk0 : ∀ M : MaximalSpectrum R, k M ≠ 0 := by
    intro M h0
    have := hk M
    rw [h0, pow_zero, zero_add, pow_one, Ideal.one_eq_top] at this
    exact M.isMaximal.ne_top this.symm
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, I = ∏ M ∈ (univ : Finset (MaximalSpectrum R)), M.asIdeal ^ k M :=
    ⟨_, rfl⟩
  have hIinf : I = ⨅ M ∈ (univ : Finset (MaximalSpectrum R)), M.asIdeal ^ k M := by
    rw [hI]
    apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
    intro M _ N _ hMN
    exact (Ideal.isCoprime_of_isMaximal (fun h => hMN (MaximalSpectrum.ext h))).pow
  have hmem : ∀ y, y ∈ I ↔ ∀ M : MaximalSpectrum R, y ∈ M.asIdeal ^ k M := by
    intro y; rw [hIinf]; simp [Submodule.mem_iInf]
  have hII : I ≤ I • I := by
    rw [Ideal.smul_eq_mul, hI, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl (fun M _ => ?_))
    rw [← pow_add, pow_add_eq M.asIdeal (k M) (hk M) (k M)]
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨r, hrI, hr⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I I hfg hII
  have hrM : ∀ M : MaximalSpectrum R, r ∈ M.asIdeal :=
    fun M => Ideal.pow_le_self (hk0 M) ((hmem r).1 hrI M)
  have hu : IsUnit (1 - r) := by
    by_contra hnu
    have hne : Ideal.span ({1 - r} : Set R) ≠ ⊤ :=
      fun h => hnu (Ideal.span_singleton_eq_top.1 h)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have h1 : 1 - r ∈ M := hle (Ideal.subset_span rfl)
    have h2 : r ∈ M := hrM ⟨M, hM⟩
    have : (1 : R) ∈ M := by simpa using M.add_mem h1 h2
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 this)
  have hzI : z ∈ I := (hmem z).2 hz
  have h0 : (1 - r) * z = 0 := by
    have := hr z hzI
    rw [smul_eq_mul] at this
    rw [sub_mul, one_mul, this, sub_self]
  exact (hu.mul_right_eq_zero).1 h0

/-- **Theorem A (finite commutative rings), parametrised form.** Let `k M` satisfy
`M ^ k M = M ^ (k M + 1)` for every maximal ideal `M`. If every sequence of length `ℓ` over
`Rˣ × ∏_M C_{k M}` has a nonempty product-one subsequence, then every sequence of length `ℓ`
over `R` has a nonempty subsequence with idempotent product. -/
theorem ring_hasIdemSub (k : MaximalSpectrum R → ℕ)
    (hk : ∀ M : MaximalSpectrum R, M.asIdeal ^ k M = M.asIdeal ^ (k M + 1)) (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (k M))),
      HasOneSub u)
    (t : Fin ℓ → R) : HasIdemSub t := by
  obtain ⟨s, hs, hprod⟩ := hD (fun a => liftR k (t a))
  refine ⟨s, hs, ?_⟩
  have hU : ∏ a ∈ s, gUnit (t a) = 1 := by
    have := congrArg Prod.fst hprod
    simpa [liftR, Prod.fst_prod] using this
  have hC : ∀ M, ∏ a ∈ s, ctr k (t a) M = 1 := by
    intro M
    have := congrArg (fun z => z.2 M) hprod
    simpa [liftR, Prod.snd_prod, Finset.prod_apply] using this
  have h0 := eq_zero_of_mem_pow_all k hk _ (fun M => coord_mem k M s t hU (hC M))
  show (∏ a ∈ s, t a) * (∏ a ∈ s, t a) = ∏ a ∈ s, t a
  exact (sub_eq_zero.1 h0).symm

end RingA

section Lower

variable {R : Type*} [CommRing R] [Finite R]

theorem exists_pow_eq_pow_succ (I : Ideal R) : ∃ k, I ^ k = I ^ (k + 1) := by
  have : Finite (Ideal R) :=
    Finite.of_injective (fun J : Ideal R => (J : Set R)) SetLike.coe_injective
  have key : ∀ a b : ℕ, a < b → I ^ a = I ^ b → I ^ a = I ^ (a + 1) := by
    intro a b hlt h
    apply le_antisymm
    · calc I ^ a = I ^ b := h
        _ ≤ I ^ (a + 1) := Ideal.pow_le_pow_right (by omega)
    · exact Ideal.pow_le_pow_right (by omega)
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => I ^ m)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a, key a b hlt h⟩
  · exact ⟨b, key b a hlt h.symm⟩

open Classical in
/-- Wang's index `Ind(I)`: the least `k` with `I ^ k = I ^ (k + 1)`. -/
noncomputable def ind (I : Ideal R) : ℕ := Nat.find (exists_pow_eq_pow_succ I)

open Classical in
theorem ind_spec (I : Ideal R) : I ^ ind I = I ^ (ind I + 1) :=
  Nat.find_spec (exists_pow_eq_pow_succ I)

open Classical in
theorem ind_min (I : Ideal R) {j : ℕ} (hj : j < ind I) : I ^ j ≠ I ^ (j + 1) :=
  Nat.find_min (exists_pow_eq_pow_succ I) hj

theorem ind_pos (M : MaximalSpectrum R) : 0 < ind M.asIdeal := by
  rcases Nat.eq_zero_or_pos (ind M.asIdeal) with h | h
  · have := ind_spec M.asIdeal
    rw [h, pow_zero, zero_add, pow_one, Ideal.one_eq_top] at this
    exact absurd this.symm M.isMaximal.ne_top
  · exact h

instance (M : MaximalSpectrum R) : NeZero (ind M.asIdeal) := ⟨(ind_pos M).ne'⟩

/-- **Theorem A with Wang's index.** -/
theorem ring_hasIdemSub_ind (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (ind M.asIdeal))),
      HasOneSub u)
    (t : Fin ℓ → R) : HasIdemSub t :=
  ring_hasIdemSub (fun M => ind M.asIdeal) (fun M => ind_spec M.asIdeal) ℓ hD t

omit [Finite R] in
/-- `I ^ j` is generated by products of `j` elements of `I`. -/
theorem pow_le_of_prod_mem (I : Ideal R) : ∀ (j : ℕ) (N : Ideal R),
    (∀ x : Fin j → R, (∀ i, x i ∈ I) → ∏ i, x i ∈ N) → I ^ j ≤ N := by
  intro j
  induction j with
  | zero =>
    intro N h
    have h1 : (1 : R) ∈ N := by simpa using h (fun i => i.elim0) (fun i => i.elim0)
    rw [pow_zero, Ideal.one_eq_top, (Ideal.eq_top_iff_one N).2 h1]
  | succ j ih =>
    intro N h
    rw [pow_succ]
    refine Ideal.mul_le.2 (fun r hr s hs => ?_)
    have hle : I ^ j ≤ Submodule.comap (LinearMap.mulRight R s) N := by
      apply ih
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mulRight_apply]
      have hmem : ∀ i, (Fin.snoc x s : Fin (j + 1) → R) i ∈ I := by
        intro i
        cases i using Fin.lastCases with
        | last => simpa using hs
        | cast i => simpa using hx i
      have := h (Fin.snoc x s) hmem
      simpa [Fin.prod_univ_castSucc] using this
    have := hle hr
    rwa [Submodule.mem_comap, LinearMap.mulRight_apply] at this

theorem exists_family (M : MaximalSpectrum R) :
    ∃ x : Fin (ind M.asIdeal - 1) → R, (∀ i, x i ∈ M.asIdeal) ∧
      ∏ i, x i ∉ M.asIdeal ^ ind M.asIdeal := by
  by_contra hcon
  push_neg at hcon
  have hle := pow_le_of_prod_mem M.asIdeal (ind M.asIdeal - 1) _ hcon
  have hk := ind_pos M
  have hne := ind_min M.asIdeal (j := ind M.asIdeal - 1) (by omega)
  rw [Nat.sub_add_cancel hk] at hne
  exact hne (le_antisymm hle (Ideal.pow_le_pow_right (by omega)))

theorem exists_sep (M : MaximalSpectrum R) (k : ℕ) :
    ∃ f g : R, f ∈ M.asIdeal ^ k ∧ (∀ N : MaximalSpectrum R, N ≠ M → g ∈ N.asIdeal) ∧
      f + g = 1 := by
  classical
  let _ := Fintype.ofFinite (MaximalSpectrum R)
  have hc : IsCoprime (M.asIdeal ^ k)
      (⨅ N ∈ ((univ : Finset (MaximalSpectrum R)).erase M), N.asIdeal) := by
    apply Ideal.isCoprime_biInf
    intro N hN
    exact (Ideal.isCoprime_of_isMaximal
      (fun h => (Finset.ne_of_mem_erase hN) (MaximalSpectrum.ext h).symm)).pow_left
  obtain ⟨f, hf, g, hg, hfg⟩ := Ideal.isCoprime_iff_exists.1 hc
  refine ⟨f, g, hf, fun N hN => ?_, hfg⟩
  simp only [Submodule.mem_iInf] at hg
  exact hg N (Finset.mem_erase.2 ⟨hN, Finset.mem_univ _⟩)

theorem exists_family' (M : MaximalSpectrum R) :
    ∃ y : Fin (ind M.asIdeal - 1) → R, (∀ i, y i ∈ M.asIdeal) ∧
      (∀ i, ∀ N : MaximalSpectrum R, N ≠ M → y i ∉ N.asIdeal) ∧
      ∏ i, y i ∉ M.asIdeal ^ ind M.asIdeal := by
  obtain ⟨x, hxM, hxP⟩ := exists_family M
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_sep M (ind M.asIdeal)
  have hfM : f ∈ M.asIdeal := Ideal.pow_le_self (ind_pos M).ne' hf
  refine ⟨fun i => x i * g + f, fun i => ?_, fun i N hN hyN => ?_, fun hP => hxP ?_⟩
  · exact M.asIdeal.add_mem (Ideal.mul_mem_right _ _ (hxM i)) hfM
  · have h1 : x i * g + f - 1 ∈ N.asIdeal := by
      have : x i * g + f - 1 = g * (x i - 1) := by linear_combination hfg
      rw [this]; exact Ideal.mul_mem_right _ _ (hg N hN)
    have : (1 : R) ∈ N.asIdeal := by
      have := N.asIdeal.sub_mem hyN h1
      simpa using this
    exact N.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · have hq : Ideal.Quotient.mk (M.asIdeal ^ ind M.asIdeal) (∏ i, (x i * g + f))
        = Ideal.Quotient.mk (M.asIdeal ^ ind M.asIdeal) (∏ i, x i) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Ideal.Quotient.eq]
      have : x i * g + f - x i = f * (1 - x i) := by linear_combination (x i) * hfg
      rw [this]; exact Ideal.mul_mem_right _ _ hf
    have h3 := (Ideal.Quotient.eq).1 hq
    beta_reduce at hP
    have h2 := (M.asIdeal ^ ind M.asIdeal).sub_mem hP h3
    simpa using h2

omit [Finite R] in
theorem mem_pow_of_mul_mem (M : Ideal R) [M.IsMaximal] {q r : R} (hr : r ∉ M) :
    ∀ k, q * r ∈ M ^ k → q ∈ M ^ k := by
  obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv inferInstance hr
  intro k hk
  have key : ∀ j ≤ k, q ∈ M ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hqj := ih (by omega)
      have : q = y * (q * r) + q * i := by linear_combination (-q) * hyi
      rw [this]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hj hk)
      · rw [pow_succ]; exact Ideal.mul_mem_mul hqj hi
  exact key k le_rfl

/-- **The lower-bound construction (Wang).** From a product-one free sequence of units of length
`L0` one gets an idempotent-product free sequence over `R` of length `L0 + ∑_M (Ind M - 1)`. -/
theorem exists_free_seq [Fintype (MaximalSpectrum R)] {L0 : ℕ} (a : Fin L0 → Rˣ)
    (ha : ¬ HasOneSub a) :
    ∃ t : Fin (L0 + ∑ M : MaximalSpectrum R, (ind M.asIdeal - 1)) → R, ¬ HasIdemSub t := by
  classical
  choose y hyM hyN hyP using fun M : MaximalSpectrum R => exists_family' M
  let α := Fin L0 ⊕ (Σ M : MaximalSpectrum R, Fin (ind M.asIdeal - 1))
  let T : α → R := Sum.elim (fun j => (a j : R)) (fun σ => y σ.1 σ.2)
  have hfree : ∀ s : Finset α, s.Nonempty → ¬ IsIdempotentElem (∏ b ∈ s, T b) := by
    intro s hs hid
    by_cases hex : ∃ M : MaximalSpectrum R, ∃ i, (Sum.inr ⟨M, i⟩ : α) ∈ s
    · obtain ⟨M, i0, hi0⟩ := hex
      have hk := ind_pos M
      let emb : Fin (ind M.asIdeal - 1) ↪ α :=
        ⟨fun i => Sum.inr ⟨M, i⟩, Sum.inr_injective.comp sigma_mk_injective⟩
      let F : Finset α := (univ : Finset (Fin (ind M.asIdeal - 1))).map emb
      have hF : ∏ b ∈ F, T b = ∏ i, y M i := by
        simp only [F, Finset.prod_map]; rfl
      have hQM : ∏ b ∈ s, T b ∈ M.asIdeal := by
        rw [← Finset.mul_prod_erase s T hi0]
        exact Ideal.mul_mem_right _ _ (by simpa [T] using hyM M i0)
      have hQk : ∏ b ∈ s, T b ∈ M.asIdeal ^ ind M.asIdeal := by
        have hpow : (∏ b ∈ s, T b) ^ ind M.asIdeal = ∏ b ∈ s, T b := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
          rw [hj]; simpa using hid.pow_succ_eq j
        rw [← hpow]; exact Ideal.pow_mem_pow hQM _
      have hrest : ∏ b ∈ s \ F, T b ∉ M.asIdeal := by
        intro hmem
        obtain ⟨b, hb, hbM⟩ := (Ideal.IsPrime.prod_mem_iff (hp := M.isMaximal.isPrime)).1 hmem
        have hbF : b ∉ F := (Finset.mem_sdiff.1 hb).2
        rcases b with j | ⟨N, i⟩
        · exact Ideal.notMem_of_isUnit M.asIdeal (a j).isUnit (by simpa [T] using hbM)
        · have hNM : N ≠ M := by
            rintro rfl
            exact hbF (Finset.mem_map_of_mem emb (Finset.mem_univ i))
          exact hyN N i M (Ne.symm hNM) (by simpa [T] using hbM)
      have hq : ∏ b ∈ s ∩ F, T b ∈ M.asIdeal ^ ind M.asIdeal := by
        apply mem_pow_of_mul_mem M.asIdeal hrest
        rw [Finset.prod_inter_mul_prod_sdiff]; exact hQk
      have hsub : s ∩ F ⊆ F := Finset.inter_subset_right
      have hFk : ∏ b ∈ F, T b ∈ M.asIdeal ^ ind M.asIdeal := by
        rw [← Finset.prod_sdiff hsub]; exact Ideal.mul_mem_left _ _ hq
      exact hyP M (hF ▸ hFk)
    · push_neg at hex
      have hall : ∀ b ∈ s, ∃ j, b = Sum.inl j := by
        intro b hb
        rcases b with j | ⟨N, i⟩
        · exact ⟨j, rfl⟩
        · exact absurd hb (hex N i)
      let s' : Finset (Fin L0) := s.preimage Sum.inl Sum.inl_injective.injOn
      have hprod : ∏ b ∈ s, T b = ((∏ j ∈ s', a j : Rˣ) : R) := by
        rw [Units.coe_prod]
        rw [← Finset.prod_preimage Sum.inl s Sum.inl_injective.injOn T]
        · rfl
        · intro b hb hnr
          obtain ⟨j, rfl⟩ := hall b hb
          exact absurd ⟨j, rfl⟩ hnr
      have hs' : s'.Nonempty := by
        obtain ⟨b, hb⟩ := hs
        obtain ⟨j, rfl⟩ := hall b hb
        exact ⟨j, by simpa [s'] using hb⟩
      apply ha
      refine ⟨s', hs', ?_⟩
      have h1 : ((∏ j ∈ s', a j : Rˣ) : R) * ((∏ j ∈ s', a j : Rˣ) : R)
          = ((∏ j ∈ s', a j : Rˣ) : R) := by rw [← hprod]; exact hid
      have h2 : (∏ j ∈ s', a j) * (∏ j ∈ s', a j) = (∏ j ∈ s', a j) * 1 := by
        ext; simpa using h1
      exact mul_left_cancel h2
  have hcard : Fintype.card α = L0 + ∑ M : MaximalSpectrum R, (ind M.asIdeal - 1) := by
    simp [α, Fintype.card_sum, Fintype.card_sigma]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => T (e.symm i), ?_⟩
  rintro ⟨s, hs, hid⟩
  apply hfree (s.map e.symm.toEmbedding) (hs.map)
  rw [Finset.prod_map]; exact hid

end Lower

section Constants

/-- **Corollary B (equality case), stated without packaged constants.** Let `L0 + 1 = D(Rˣ)`, witnessed by
a product-one free sequence `a` of `L0` units. If every sequence of length `L0 + 1 + ∑_M (Ind M - 1)`
over `Rˣ × ∏_M C_{Ind M}` has a nonempty product-one subsequence (that is,
`D(Rˣ × ∏_M C_{Ind M}) ≤ D(Rˣ) + ∑_M (Ind M - 1)`), then every sequence of that length over `R`
has a nonempty subsequence with idempotent product, and some sequence of length one less has none.
So `I(R) = D(Rˣ) + ∑_M (Ind M - 1)`. -/
theorem corollaryB [Fintype (MaximalSpectrum R)] (L0 : ℕ) (a : Fin L0 → Rˣ) (ha : ¬ HasOneSub a)
    (hD : ∀ u : Fin (L0 + 1 + ∑ M : MaximalSpectrum R, (ind M.asIdeal - 1)) →
      Rˣ × (∀ M : MaximalSpectrum R, Multiplicative (ZMod (ind M.asIdeal))), HasOneSub u) :
    (∀ t : Fin (L0 + 1 + ∑ M : MaximalSpectrum R, (ind M.asIdeal - 1)) → R, HasIdemSub t) ∧
    (∃ t : Fin (L0 + ∑ M : MaximalSpectrum R, (ind M.asIdeal - 1)) → R, ¬ HasIdemSub t) :=
  ⟨fun t => ring_hasIdemSub_ind _ hD t, exists_free_seq a ha⟩

end Constants

end General

section Coord

variable {A : Type*} [CommRing A] (k : ℕ)

open Classical in
/-- Unit part of the lift in one coordinate. -/
noncomputable def unitPart (x : A) : Aˣ := if h : IsUnit x then h.unit else 1

open Classical in
/-- Counter part of the lift in one coordinate: `1 ∈ ZMod k` for a non-unit, `0` for a unit. -/
noncomputable def counter (x : A) : Multiplicative (ZMod k) :=
  if IsUnit x then 1 else Multiplicative.ofAdd 1

/-- One coordinate: if the unit parts and the counters of a family both multiply to one, then
the family multiplies to `0` or to `1`. -/
theorem coord_zero_or_one
    (hk : ∀ m : Multiset A, (∀ x ∈ m, ¬ IsUnit x) → k ≤ Multiset.card m → m.prod = 0)
    {α : Type*} (s : Finset α) (f : α → A)
    (hU : ∏ a ∈ s, unitPart (f a) = 1) (hC : ∏ a ∈ s, counter k (f a) = 1) :
    ∏ a ∈ s, f a = 0 ∨ ∏ a ∈ s, f a = 1 := by
  classical
  set N := s.filter (fun a => ¬ IsUnit (f a)) with hN
  -- the counters multiply to `ofAdd (card N)`
  have hC' : (N.card : ZMod k) = 0 := by
    have : ∏ a ∈ s, counter k (f a)
        = Multiplicative.ofAdd ((N.card : ℕ) • (1 : ZMod k)) := by
      unfold counter
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        ofAdd_nsmul]
    rw [this] at hC
    have h2 : ((N.card : ℕ) • (1 : ZMod k)) = 0 := by
      have := congrArg Multiplicative.toAdd hC
      simpa using this
    simpa using h2
  have hdvd : k ∣ N.card := (CharP.cast_eq_zero_iff (ZMod k) k N.card).mp hC'
  by_cases hNe : N = ∅
  · -- every factor is a unit: the product is the coercion of the product of unit parts
    right
    have hall : ∀ a ∈ s, IsUnit (f a) := by
      intro a ha
      by_contra hna
      have : a ∈ N := by rw [hN, Finset.mem_filter]; exact ⟨ha, hna⟩
      rw [hNe] at this
      exact absurd this (Finset.notMem_empty a)
    have heq : ∏ a ∈ s, f a = ∏ a ∈ s, ((unitPart (f a) : Aˣ) : A) := by
      refine Finset.prod_congr rfl ?_
      intro a ha
      simp [unitPart, hall a ha]
    rw [heq, ← Units.coe_prod, hU, Units.val_one]
  · -- at least `k` non-units: the product vanishes
    left
    have hpos : 0 < N.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hNe)
    have hkle : k ≤ N.card := Nat.le_of_dvd hpos hdvd
    have hNprod : ∏ a ∈ N, f a = 0 := by
      have := hk (N.val.map f) (by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.mp ha).2) (by rw [Multiset.card_map]; exact hkle)
      rw [Finset.prod_eq_multiset_prod]; exact this
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun a => ¬ IsUnit (f a)), ← hN, hNprod,
      zero_mul]

end Coord

section Product

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] (k : ι → ℕ)

/-- The lift of an element of `∏ i, R i` to `(∏ i, (R i)ˣ) × ∏ i, Multiplicative (ZMod (k i))`. -/
noncomputable def lift (x : ∀ i, R i) :
    (∀ i, (R i)ˣ) × (∀ i, Multiplicative (ZMod (k i))) :=
  (fun i => unitPart (x i), fun i => counter (k i) (x i))

/-- If the lifts multiply to one, the elements multiply to an idempotent. -/
theorem isIdempotentElem_of_prod_lift_eq_one
    (hk : ∀ i, ∀ m : Multiset (R i), (∀ x ∈ m, ¬ IsUnit x) → k i ≤ Multiset.card m →
      m.prod = 0)
    {α : Type*} (s : Finset α) (t : α → ∀ i, R i)
    (h : ∏ a ∈ s, lift k (t a) = 1) : IsIdempotentElem (∏ a ∈ s, t a) := by
  have h1 : ∀ i, ∏ a ∈ s, unitPart (t a i) = 1 := by
    intro i
    have := congrArg (fun z => z.1 i) h
    simpa [lift, Prod.fst_prod, Finset.prod_apply] using this
  have h2 : ∀ i, ∏ a ∈ s, counter (k i) (t a i) = 1 := by
    intro i
    have := congrArg (fun z => z.2 i) h
    simpa [lift, Prod.snd_prod, Finset.prod_apply] using this
  show (∏ a ∈ s, t a) * (∏ a ∈ s, t a) = ∏ a ∈ s, t a
  funext i
  rw [Pi.mul_apply, Finset.prod_apply]
  rcases coord_zero_or_one (k i) (hk i) s (fun a => t a i) (h1 i) (h2 i) with h0 | h0 <;>
    simp [h0]

/-- **Main theorem (abstract form).** If every sequence of length `ℓ` over the group
`(∏ i, (R i)ˣ) × ∏ i, C_{k i}` has a nonempty product-one subsequence, then every sequence of
length `ℓ` over `∏ i, R i` has a nonempty subsequence whose product is idempotent. -/
theorem hasIdemSub_of_hasOneSub
    (hk : ∀ i, ∀ m : Multiset (R i), (∀ x ∈ m, ¬ IsUnit x) → k i ≤ Multiset.card m →
      m.prod = 0)
    (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → (∀ i, (R i)ˣ) × (∀ i, Multiplicative (ZMod (k i))), HasOneSub u)
    (t : Fin ℓ → ∀ i, R i) : HasIdemSub t := by
  obtain ⟨s, hs, hprod⟩ := hD (fun a => lift k (t a))
  exact ⟨s, hs, isIdempotentElem_of_prod_lift_eq_one k hk s t hprod⟩

end Product

section ZModCase

/-- In `ZMod (p ^ e)` every product of at least `e` non-units vanishes. -/
theorem zmod_prime_pow_hk (p e : ℕ) (hp : p.Prime) (m : Multiset (ZMod (p ^ e)))
    (hm : ∀ x ∈ m, ¬ IsUnit x) (hc : e ≤ Multiset.card m) : m.prod = 0 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  -- each non-unit is a multiple of `p`
  have hdiv : ∀ x ∈ m, (p : ZMod (p ^ e)) ∣ x := by
    intro x hx
    have hnu := hm x hx
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hnu
    have hpx : p ∣ x.val := by
      by_contra hnd
      exact hnu (Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm)
    obtain ⟨c, hc⟩ := hpx
    refine ⟨(c : ZMod (p ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul]
  have hpow : (p : ZMod (p ^ e)) ^ (Multiset.card m) ∣ m.prod := by
    clear hm hc
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_dvd_mul (hdiv a (Multiset.mem_cons_self a m))
        (ih (fun x hx => hdiv x (Multiset.mem_cons_of_mem hx)))
  have hzero : (p : ZMod (p ^ e)) ^ (Multiset.card m) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
    rw [hd, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [hzero] at hpow
  exact zero_dvd_iff.mp hpow

/-- **Main theorem for `ℤ/nℤ`.** Write `n = ∏ p ^ e_p`. If every sequence of length `ℓ` over the
group `(∏ p, (ℤ/p^{e_p})ˣ) × ∏ p, C_{e_p}` (that is, `(ℤ/nℤ)ˣ × ∏ C_{e_p}`) has a nonempty
product-one subsequence, then every sequence of length `ℓ` over `ℤ/nℤ` has a nonempty subsequence
whose product is idempotent. In other words `I(ℤ/nℤ) ≤ D((ℤ/nℤ)ˣ × ∏_{p ∣ n} C_{e_p})`. -/
theorem zmod_hasIdemSub (n : ℕ) (hn : n ≠ 0) (ℓ : ℕ)
    (hD : ∀ u : Fin ℓ → (∀ p : n.primeFactors, (ZMod ((p : ℕ) ^ n.factorization p))ˣ) ×
        (∀ p : n.primeFactors, Multiplicative (ZMod (n.factorization p))), HasOneSub u)
    (t : Fin ℓ → ZMod n) : HasIdemSub t := by
  let e := ZMod.equivPi n hn
  have hk : ∀ p : n.primeFactors, ∀ m : Multiset (ZMod ((p : ℕ) ^ n.factorization p)),
      (∀ x ∈ m, ¬ IsUnit x) → n.factorization p ≤ Multiset.card m → m.prod = 0 :=
    fun p m hm hc => zmod_prime_pow_hk p (n.factorization p)
      (Nat.prime_of_mem_primeFactors p.2) m hm hc
  obtain ⟨s, hs, hidem⟩ :=
    hasIdemSub_of_hasOneSub (fun p : n.primeFactors => n.factorization p) hk ℓ hD
      (fun a => e (t a))
  refine ⟨s, hs, ?_⟩
  have : IsIdempotentElem (e (∏ a ∈ s, t a)) := by rw [map_prod]; exact hidem
  have h2 := this.map e.symm
  simpa using h2

end ZModCase

section Sanity

/-- Non-vacuity of the hypothesis of Theorem A: in a finite commutative group every sequence of
length `|G|` has a nonempty subsequence with product one (so `D(G) ≤ |G|`). -/
theorem hasOneSub_of_card {G : Type*} [CommGroup G] [Finite G] (u : Fin (Nat.card G) → G) :
    HasOneSub u := by
  classical
  let P : Fin (Nat.card G + 1) → G :=
    fun i => ∏ a ∈ univ.filter (fun a : Fin (Nat.card G) => a.val < i.val), u a
  have key : ∀ i j : Fin (Nat.card G + 1), i.val < j.val → P i = P j → HasOneSub u := by
    intro i j hlt hP
    refine ⟨univ.filter (fun a : Fin (Nat.card G) => i.val ≤ a.val ∧ a.val < j.val), ?_, ?_⟩
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp [hlt]
    · have hsplit : P j = P i * ∏ a ∈ univ.filter
          (fun a : Fin (Nat.card G) => i.val ≤ a.val ∧ a.val < j.val), u a := by
        simp only [P]
        rw [← Finset.prod_filter_mul_prod_filter_not
          (univ.filter (fun a : Fin (Nat.card G) => a.val < j.val))
          (fun a : Fin (Nat.card G) => a.val < i.val)]
        congr 1
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h <;> omega
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h <;> omega
      rw [← hP] at hsplit
      exact mul_left_cancel (hsplit.symm.trans (mul_one _).symm)
  let _ := Fintype.ofFinite G
  obtain ⟨i, j, hij, hPij⟩ := Fintype.exists_ne_map_eq_of_card_lt P
    (by simp [Nat.card_eq_fintype_card])
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h hPij
  · exact key j i h hPij.symm

end Sanity

end EBLift
