import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-! Monoids whose contracted algebra is Frobenius, although the sets `I_χ` are not ideals (Theorem 1), and the reason why
this cannot happen for a cyclic unit group when the orbit monoid `M/G` is well defined (Theorem 2). -/

set_option linter.unusedSectionVars false
namespace OAMD.FrobeniusMonoid
open MonoidAlgebra

/-- the ideal of `ℂ[M]` spanned by the zero element of `M` -/
noncomputable abbrev zeroIdeal (M : Type) [MonoidWithZero M] : Ideal (MonoidAlgebra ℂ M) :=
  Ideal.span {single (0 : M) (1 : ℂ)}

lemma zero_central {M : Type} [MonoidWithZero M] (y : MonoidAlgebra ℂ M) :
    single (0 : M) (1 : ℂ) * y = y * single (0 : M) 1 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, add_mul, hf, hg]
  | single m r => simp [single_mul_single]

instance zeroIdeal_twoSided (M : Type) [MonoidWithZero M] : (zeroIdeal M).IsTwoSided := ⟨by
  intro x y hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [mul_assoc, zero_central, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)⟩

/-- the contracted monoid algebra `ℂ₀M = ℂM / ℂ0` -/
abbrev Contracted (M : Type) [MonoidWithZero M] : Type := MonoidAlgebra ℂ M ⧸ zeroIdeal M

/-- a ℂ-algebra is Frobenius if it has a linear form `l` with `(x,y) ↦ l (x*y)` nondegenerate -/
def IsFrobenius (A : Type) [Ring A] [Algebra ℂ A] : Prop :=
  ∃ l : A →ₗ[ℂ] ℂ, (∀ x, (∀ y, l (x * y) = 0) → x = 0) ∧ ∀ y, (∀ x, l (x * y) = 0) → y = 0

noncomputable def form {M : Type} (f : M → ℂ) : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ where
  toFun x := x.coeff.sum fun m c => c * f m
  map_add' x y := by
    rw [coeff_add]; exact Finsupp.sum_add_index' (by simp) (by intros; ring)
  map_smul' r x := by
    rw [coeff_smul, Finsupp.sum_smul_index (by simp)]
    simp [Finsupp.mul_sum, mul_assoc]

lemma form_single {M : Type} (f : M → ℂ) (m : M) (c : ℂ) : form f (single m c) = c * f m := by
  simp [form, coeff_single]

lemma form_mul_single {M : Type} [MonoidWithZero M] [Fintype M] (f : M → ℂ) (x : MonoidAlgebra ℂ M) (v : M) :
    form f (x * single v 1) = ∑ m, x.coeff m * f (m * v) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => rw [add_mul, map_add, hg, hh, ← Finset.sum_add_distrib]; simp [coeff_add, add_mul]
  | single m r => classical simp [single_mul_single, form_single, coeff_single, Finsupp.single_apply]

lemma form_single_mul {M : Type} [MonoidWithZero M] [Fintype M] (f : M → ℂ) (x : MonoidAlgebra ℂ M) (v : M) :
    form f (single v 1 * x) = ∑ m, x.coeff m * f (v * m) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => rw [mul_add, map_add, hg, hh, ← Finset.sum_add_distrib]; simp [coeff_add, add_mul]
  | single m r => classical simp [single_mul_single, form_single, coeff_single, Finsupp.single_apply]

lemma mem_zeroIdeal {M : Type} [MonoidWithZero M] (x : MonoidAlgebra ℂ M)
    (h : ∀ m, m ≠ 0 → x.coeff m = 0) : x ∈ zeroIdeal M := by
  have : x = single 0 (x.coeff 0) * single 0 1 := by
    rw [single_mul_single]; ext m
    by_cases hm : m = 0
    · subst hm; simp [coeff_single]
    · rw [h m hm]; simp [coeff_single, Ne.symm hm]
  rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem frobenius_of_form {M : Type} [MonoidWithZero M] [Fintype M] (f : M → ℂ) (f0 : f 0 = 0)
    (hl : ∀ c : M → ℂ, (∀ v, ∑ m, c m * f (m * v) = 0) → ∀ m, m ≠ 0 → c m = 0)
    (hr : ∀ c : M → ℂ, (∀ v, ∑ m, c m * f (v * m) = 0) → ∀ m, m ≠ 0 → c m = 0) :
    IsFrobenius (Contracted M) := by
  have ker : (zeroIdeal M).restrictScalars ℂ ≤ LinearMap.ker (form f) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (Submodule.restrictScalars_mem ℂ _ _ |>.1 hx)
    rw [LinearMap.mem_ker, ]
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh =>
      rw [add_mul, map_add, hg, hh, add_zero] <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    | single m r => simp [single_mul_single, form_single, f0]
  let l : Contracted M →ₗ[ℂ] ℂ := Submodule.liftQ ((zeroIdeal M).restrictScalars ℂ) (form f) ker
  have hlift : ∀ x : MonoidAlgebra ℂ M, l (Ideal.Quotient.mk (zeroIdeal M) x) = form f x := fun x => rfl
  refine ⟨l, ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_zeroIdeal x (hl x.coeff fun v => ?_))
    rw [← form_mul_single, ← hlift, map_mul]; exact hx _
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_zeroIdeal x (hr x.coeff fun v => ?_))
    rw [← form_single_mul, ← hlift, map_mul]; exact hx _

/-- `I_χ`: the elements whose left stabiliser in the unit group is not inside `ker χ` -/
def Iχ {M : Type} [Monoid M] (χ : Mˣ →* ℂˣ) : Set M := {m | ∃ g : Mˣ, (g : M) * m = m ∧ χ g ≠ 1}

lemma mem_zeroIdeal_iff {M : Type} [MonoidWithZero M] (x : MonoidAlgebra ℂ M) :
    x ∈ zeroIdeal M ↔ ∃ c : ℂ, x = single 0 c := by
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add g h hg hh =>
      obtain ⟨c, hc⟩ := hg (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      obtain ⟨e, he⟩ := hh (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      exact ⟨c + e, by rw [add_mul, hc, he, single_add]⟩
    | single m r => exact ⟨r, by simp [single_mul_single]⟩
  · rintro ⟨c, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨single 0 c, by simp [single_mul_single]⟩

/-- `ℂ₀M` is Frobenius iff `ℂM` has a linear form killing `0 ∈ M` whose two radicals are `ℂ0`. -/
theorem isFrobenius_iff {M : Type} [MonoidWithZero M] : IsFrobenius (Contracted M) ↔
    ∃ l : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ, l (single 0 1) = 0 ∧
      (∀ x, (∀ y, l (x * y) = 0) → ∃ c : ℂ, x = single 0 c) ∧
      ∀ y, (∀ x, l (x * y) = 0) → ∃ c : ℂ, y = single 0 c := by
  have z0 : ∀ c : ℂ, Ideal.Quotient.mk (zeroIdeal M) (single 0 c) = 0 := fun c =>
    Ideal.Quotient.eq_zero_iff_mem.2 ((mem_zeroIdeal_iff _).2 ⟨c, rfl⟩)
  constructor
  · rintro ⟨l, h1, h2⟩
    let k : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ :=
      { toFun := fun x => l (Ideal.Quotient.mk (zeroIdeal M) x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun r x => l.map_smul r (Ideal.Quotient.mk (zeroIdeal M) x) }
    have hk : ∀ x, k x = l (Ideal.Quotient.mk (zeroIdeal M) x) := fun _ => rfl
    refine ⟨k, by rw [hk, z0, map_zero], fun x hx => ?_, fun x hx => ?_⟩
    · refine (mem_zeroIdeal_iff x).1 (Ideal.Quotient.eq_zero_iff_mem.1 (h1 _ fun y => ?_))
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← hk]; exact hx y
    · refine (mem_zeroIdeal_iff x).1 (Ideal.Quotient.eq_zero_iff_mem.1 (h2 _ fun y => ?_))
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← hk]; exact hx y
  · rintro ⟨k, h0, h1, h2⟩
    have ker : (zeroIdeal M).restrictScalars ℂ ≤ LinearMap.ker k := by
      intro x hx
      obtain ⟨c, rfl⟩ := (mem_zeroIdeal_iff x).1 hx
      have : (single (0 : M) c : MonoidAlgebra ℂ M) = c • single 0 1 := by rw [smul_single, smul_eq_mul, mul_one]
      rw [LinearMap.mem_ker, this, map_smul, h0, smul_zero]
    let l : Contracted M →ₗ[ℂ] ℂ := Submodule.liftQ ((zeroIdeal M).restrictScalars ℂ) k ker
    have hk : ∀ x, l (Ideal.Quotient.mk (zeroIdeal M) x) = k x := fun _ => rfl
    refine ⟨l, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, rfl⟩ := h1 x fun y => by rw [← hk, map_mul]; exact hx _
      exact z0 c
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, rfl⟩ := h2 x fun y => by rw [← hk, map_mul]; exact hx _
      exact z0 c

/-- The conditions on the monoid in Open Problem 3.10 other than "the unit group is abelian": the nonunits form a
nilpotent ideal and all idempotents are central. -/
def NilpotentNonunits (M : Type) [MonoidWithZero M] : Prop :=
  (∀ m n : M, ¬ IsUnit m → ¬ IsUnit (m * n) ∧ ¬ IsUnit (n * m)) ∧
  (∃ k, ∀ l : List M, l.length = k → (∀ m ∈ l, ¬ IsUnit m) → l.prod = 0) ∧
  ∀ e : M, e * e = e → ∀ m, e * m = m * e

/-- The monoid of Theorem 1.  Generators: the units `u g` and `x`, `a`, `y`, with `xg = x`, `ga = a`,
`gy = yg = y`, `xa = s`, `gs = sg`, `(ah)(gx) = b` if `hg = 1` and `0` otherwise, `sy = ys = b`.
Normal forms: `x g = gx`, `a g = ag`, `s g = gs`, `ay`, `yx`; `z` is the zero. -/
inductive El (G : Type) | z | u (g : G) | x (g : G) | a (g : G) | y | s (g : G) | ay | yx | b
  deriving DecidableEq

namespace El
variable {G : Type} [Group G] [DecidableEq G]

def mul : El G → El G → El G
  | u g, u h => u (g * h) | u k, x g => x (k * g) | u _, a g => a g | u _, y => y
  | u k, s g => s (k * g) | u _, ay => ay | u _, yx => yx | u _, b => b
  | x g, u _ => x g | a g, u k => a (g * k) | y, u _ => y | s g, u k => s (g * k)
  | ay, u _ => ay | yx, u _ => yx | b, u _ => b
  | x g, a h => s (g * h) | a h, x g => if h * g = 1 then b else z
  | a _, y => ay | y, x _ => yx
  | s _, y => b | y, s _ => b | x _, ay => b | yx, a _ => b | ay, x _ => b | a _, yx => b
  | _, _ => z

instance : MonoidWithZero (El G) where
  mul := mul
  one := u 1
  zero := z
  mul_assoc p q r := by
    change mul (mul p q) r = mul p (mul q r)
    cases p <;> cases q <;> cases r <;> first | rfl | (simp only [mul, mul_assoc]; done) |
      (simp only [mul]; split_ifs <;> simp_all)
  one_mul p := by change mul (u 1) p = p; cases p <;> simp [mul]
  mul_one p := by change mul p (u 1) = p; cases p <;> simp [mul]
  zero_mul p := by change mul z p = z; cases p <;> rfl
  mul_zero p := by change mul p z = z; cases p <;> rfl

lemma mul_eq (p q : El G) : p * q = mul p q := rfl
lemma one_eq : (1 : El G) = u 1 := rfl
lemma zero_eq : (0 : El G) = z := rfl

/-- an explicit list of the elements, used to sum over them -/
def equiv (G : Type) : El G ≃ (Unit ⊕ G ⊕ G ⊕ G) ⊕ (Unit ⊕ G ⊕ Unit ⊕ Unit ⊕ Unit) where
  toFun
    | z => .inl (.inl ()) | u g => .inl (.inr (.inl g)) | x g => .inl (.inr (.inr (.inl g)))
    | a g => .inl (.inr (.inr (.inr g))) | y => .inr (.inl ()) | s g => .inr (.inr (.inl g))
    | ay => .inr (.inr (.inr (.inl ()))) | yx => .inr (.inr (.inr (.inr (.inl ()))))
    | b => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl (.inl ()) => z | .inl (.inr (.inl g)) => u g | .inl (.inr (.inr (.inl g))) => x g
    | .inl (.inr (.inr (.inr g))) => a g | .inr (.inl ()) => y | .inr (.inr (.inl g)) => s g
    | .inr (.inr (.inr (.inl ()))) => ay | .inr (.inr (.inr (.inr (.inl ())))) => yx
    | .inr (.inr (.inr (.inr (.inr ())))) => b
  left_inv m := by cases m <;> rfl
  right_inv m := by rcases m with (_ | _ | _ | _) | (_ | _ | _ | _ | _) <;> rfl

instance [Fintype G] : Fintype (El G) := Fintype.ofEquiv _ (equiv G).symm

omit [Group G] [DecidableEq G] in
lemma sum_eq [Fintype G] (F : El G → ℂ) : ∑ m, F m = F z + ∑ g, F (u g) + ∑ g, F (x g) + ∑ g, F (a g)
    + F y + ∑ g, F (s g) + F ay + F yx + F b := by
  rw [← Equiv.sum_comp (equiv G).symm F]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [equiv, Equiv.coe_fn_symm_mk]
  ring

omit [Group G] [DecidableEq G] in
lemma card_eq [Fintype G] : Fintype.card (El G) = 4 * Fintype.card G + 5 := by
  rw [Fintype.card_congr (equiv G)]; simp only [Fintype.card_sum, Fintype.card_unit]; ring

/-- the linear form -/
def f : El G → ℂ
  | s g => if g = 1 then 1 else 0
  | b => 1
  | _ => 0

lemma f_ite (p : Prop) [Decidable p] (m n : El G) :
    f (if p then m else n) = if p then f m else f n := apply_ite f p m n
lemma f_z : f (z : El G) = 0 := rfl
lemma f_u (g : G) : f (u g) = 0 := rfl
lemma f_x (g : G) : f (x g) = 0 := rfl
lemma f_a (g : G) : f (a g) = 0 := rfl
lemma f_y : f (y : El G) = 0 := rfl
lemma f_s (g : G) : f (s g) = if g = 1 then 1 else 0 := rfl
lemma f_ay : f (ay : El G) = 0 := rfl
lemma f_yx : f (yx : El G) = 0 := rfl
lemma f_b : f (b : El G) = 1 := rfl

lemma f_symm (p q : El G) : f (p * q) = f (q * p) := by
  simp only [mul_eq]
  cases p <;> cases q <;> simp only [mul, f_ite, f_z, f_u, f_a, f_x, f_y, f_ay, f_yx, f_s, f_b] <;>
    split_ifs <;> simp_all only [mul_eq_one_iff_eq_inv, inv_inv, not_true_eq_false]

omit [DecidableEq G] in
lemma pair_zero [Fintype G] {F : G → ℂ} {C : ℂ} (h : ∀ g, F g + C = 0) (h0 : ∑ g, F g = 0) :
    C = 0 ∧ ∀ g, F g = 0 := by
  have n0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have F' : ∀ g, F g = -C := fun g => by linear_combination h g
  simp only [F', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have C0 : C = 0 := by simpa [n0] using h0
  exact ⟨C0, fun g => by rw [F', C0, neg_zero]⟩

lemma nondeg [Fintype G] (c : El G → ℂ) (H : ∀ v, ∑ m, c m * f (m * v) = 0) :
    ∀ m, m ≠ 0 → c m = 0 := by
  simp only [sum_eq, mul_eq] at H
  have e1 := H b
  have e2 := fun h => H (s h⁻¹)
  have e3 := H y
  have e4 := fun h => H (u h⁻¹)
  have e5 := H ay
  have e6 := fun h => H (a h⁻¹)
  have e7 := H yx
  have e8 := fun h => H (x h⁻¹)
  clear H
  simp only [mul, f_ite, f_z, f_u, f_a, f_x, f_y, f_ay, f_yx, f_s, f_b, mul_inv_eq_one, mul_ite, mul_one,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨cy, cu⟩ := pair_zero e2 e1
  obtain ⟨cb, cs⟩ := pair_zero e4 e3
  obtain ⟨cyx, cx⟩ := pair_zero e6 e5
  obtain ⟨cay, ca⟩ := pair_zero e8 e7
  intro m hm
  cases m with
  | z => exact absurd rfl hm
  | u g => exact cu g
  | x g => exact cx g
  | a g => exact ca g
  | y => exact cy
  | s g => exact cs g
  | ay => exact cay
  | yx => exact cyx
  | b => exact cb

theorem frobenius [Fintype G] : IsFrobenius (Contracted (El G)) :=
  frobenius_of_form f rfl nondeg fun c h => nondeg c fun v => by simpa only [f_symm] using h v

/-- length filtration -/
def d : El G → ℕ
  | u _ => 0 | x _ => 1 | a _ => 1 | y => 1 | s _ => 2 | ay => 2 | yx => 2 | b => 3 | z => 4

lemma isUnit_iff (m : El G) : IsUnit m ↔ ∃ g, m = u g := by
  constructor
  · rintro ⟨⟨p, q, h, -⟩, rfl⟩
    change mul p q = u 1 at h
    change ∃ g, p = u g
    cases p <;> cases q <;> simp only [mul] at h <;> (try split_ifs at h) <;> simp_all
  · rintro ⟨g, rfl⟩
    exact ⟨⟨u g, u g⁻¹, by simp [mul_eq, mul, one_eq], by simp [mul_eq, mul, one_eq]⟩, rfl⟩

lemma d_mul (p q : El G) : min 4 (d p + d q) ≤ d (p * q) := by
  rw [mul_eq]
  cases p <;> cases q <;> simp only [mul] <;> (try split_ifs) <;> simp [d]

lemma d_pos {m : El G} (h : ¬ IsUnit m) : 1 ≤ d m := by
  rw [isUnit_iff] at h
  cases m <;> simp_all [d]

lemma d_list : ∀ l : List (El G), (∀ m ∈ l, ¬ IsUnit m) → min 4 l.length ≤ d l.prod
  | [], _ => by simp
  | m :: l, h => by
    have h1 := d_list l fun k hk => h k (List.mem_cons_of_mem _ hk)
    have h2 := d_pos (h m List.mem_cons_self)
    have h3 := d_mul m l.prod
    rw [List.prod_cons, List.length_cons]; omega

lemma eq_zero_of_d {m : El G} (h : 4 ≤ d m) : m = 0 := by
  cases m <;> simp [d] at h; rfl

lemma nonunit_mul {m : El G} (h : ¬ IsUnit m) (n : El G) : ¬ IsUnit (m * n) ∧ ¬ IsUnit (n * m) := by
  have h2 := d_pos h
  constructor <;> intro hu <;> obtain ⟨g, hg⟩ := (isUnit_iff _).1 hu
  · have h3 : min 4 (d m + d n) ≤ d (u g) := hg ▸ d_mul m n
    change _ ≤ 0 at h3; omega
  · have h3 : min 4 (d n + d m) ≤ d (u g) := hg ▸ d_mul n m
    change _ ≤ 0 at h3; omega

lemma idem (e : El G) (h : e * e = e) : e = 0 ∨ e = 1 := by
  rw [mul_eq] at h
  cases e <;> simp only [mul] at h <;> simp_all [zero_eq, one_eq]

def unitsHom : G →* (El G)ˣ where
  toFun g := ⟨u g, u g⁻¹, by simp [mul_eq, mul, one_eq], by simp [mul_eq, mul, one_eq]⟩
  map_one' := by ext; rfl
  map_mul' g h := by ext; rfl

lemma unitsHom_bij : Function.Bijective (unitsHom (G := G)) := by
  constructor
  · intro g h e
    have : u g = u h := congrArg Units.val e
    simpa using this
  · intro v
    obtain ⟨g, hg⟩ := (isUnit_iff _).1 v.isUnit
    exact ⟨g, Units.ext hg.symm⟩

lemma four_nonunits (l : List (El G)) (hl : l.length = 4) (h : ∀ m ∈ l, ¬ IsUnit m) : l.prod = 0 :=
  eq_zero_of_d (by have := d_list l h; omega)

lemma nilpotentNonunits : NilpotentNonunits (El G) :=
  ⟨fun _ n h => nonunit_mul h n, ⟨4, four_nonunits⟩, fun e he m => by rcases idem e he with rfl | rfl <;> simp⟩

/-- For `G ≠ 1` the orbit product `(Gm)(Gn) = Gmn` is not well defined here: `aG` is not inside `Ga`. -/
lemma not_wellDefined [Nontrivial G] : ∃ (m : El G) (g : (El G)ˣ), ∀ h : (El G)ˣ, m * g ≠ h * m := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨a 1, unitsHom g, fun h e => ?_⟩
  obtain ⟨k, hk⟩ := (isUnit_iff _).1 h.isUnit
  rw [hk] at e
  have e' : a (1 * g) = (a 1 : El G) := e
  exact hg (by simpa using e')

lemma three_nonunits : ∃ m n k : El G, ¬ IsUnit m ∧ ¬ IsUnit n ∧ ¬ IsUnit k ∧ m * n * k ≠ 0 :=
  ⟨x 1, a 1, y, by simp [isUnit_iff], by simp [isUnit_iff], by simp [isUnit_iff], fun h => by cases h⟩

end El

/-- Theorem 1.  Every finite group `G` is the unit group of a finite monoid of order `4|G| + 5` in which products
of four nonunits vanish but not all products of three, whose contracted algebra is Frobenius, and for which no `I_χ` with `χ ≠ 1` is a left
ideal: one pair `a, x` works for all `χ`. -/
theorem every_group (G : Type) [Group G] [Fintype G] :
    ∃ (M : Type) (_ : MonoidWithZero M) (_ : Fintype M),
      Nonempty (Mˣ ≃* G) ∧ Fintype.card M = 4 * Fintype.card G + 5 ∧ NilpotentNonunits M ∧
      (∀ e : M, e * e = e → e = 0 ∨ e = 1) ∧
      (∀ l : List M, l.length = 4 → (∀ m ∈ l, ¬ IsUnit m) → l.prod = 0) ∧
      (∃ m n k : M, ¬ IsUnit m ∧ ¬ IsUnit n ∧ ¬ IsUnit k ∧ m * n * k ≠ 0) ∧
      (Nontrivial G → ∃ (m : M) (g : Mˣ), ∀ h : Mˣ, m * g ≠ h * m) ∧
      IsFrobenius (Contracted M) ∧
      ∃ a x : M, ∀ χ : Mˣ →* ℂˣ, χ ≠ 1 → a ∈ Iχ χ ∧ x * a ∉ Iχ χ := by
  classical
  refine ⟨El G, inferInstance, inferInstance, ⟨(MulEquiv.ofBijective _ El.unitsHom_bij).symm⟩,
    El.card_eq, El.nilpotentNonunits, El.idem, El.four_nonunits, El.three_nonunits,
    fun _ => El.not_wellDefined, El.frobenius, .a 1, .x 1, ?_⟩
  intro χ hχ
  constructor
  · obtain ⟨v, hv⟩ : ∃ v, χ v ≠ 1 := by
      by_contra h; push Not at h; exact hχ (MonoidHom.ext h)
    obtain ⟨g, hg⟩ := (El.isUnit_iff _).1 v.isUnit
    exact ⟨v, by rw [hg]; rfl, hv⟩
  · rintro ⟨v, h, hv⟩
    obtain ⟨g, hg⟩ := (El.isUnit_iff _).1 v.isUnit
    rw [hg] at h
    have h' : El.s (g * (1 * 1)) = El.s (1 * 1) := h
    have : v = 1 := Units.ext (by rw [hg]; simpa [El.one_eq] using h')
    exact hv (by rw [this, map_one])

/-- the coefficient function of a Frobenius form -/
lemma form_of_frobenius {M : Type} [MonoidWithZero M] [Fintype M] (F : IsFrobenius (Contracted M)) :
    ∃ f : M → ℂ, f 0 = 0 ∧
      ∀ c : M → ℂ, c 0 = 0 → (∀ v, ∑ m, c m * f (m * v) = 0) → c = 0 := by
  obtain ⟨l, hl, -⟩ := F
  have z0 : Ideal.Quotient.mk (zeroIdeal M) (single 0 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  refine ⟨fun m => l (Ideal.Quotient.mk (zeroIdeal M) (single m 1)), by simp [z0], fun c c0 h => ?_⟩
  let X : MonoidAlgebra ℂ M := ∑ m, c m • single m 1
  have hX : ∀ v, l (Ideal.Quotient.mk (zeroIdeal M) (X * single v 1)) = 0 := by
    intro v
    rw [← h v, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, single_mul_single, mul_one]
    exact (l.map_smul (c m) (Ideal.Quotient.mk (zeroIdeal M) (single (m * v) 1)))
  have hX' : ∀ y : MonoidAlgebra ℂ M, l (Ideal.Quotient.mk (zeroIdeal M) (X * y)) = 0 := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => rw [mul_add, map_add, map_add, hg, hh, add_zero]
    | single m r =>
      have : X * single m r = r • (X * single m 1) := by
        rw [← mul_smul_comm, smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact (l.map_smul r (Ideal.Quotient.mk (zeroIdeal M) (X * single m 1))).trans (by rw [hX, smul_zero])
  have X0 : Ideal.Quotient.mk (zeroIdeal M) X = 0 := hl _ fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]; exact hX' y
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 X0)
  have supp : ∀ w : MonoidAlgebra ℂ M, ∀ m, m ≠ 0 → (w * single 0 1).coeff m = 0 := by
    intro w m hm
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => rw [add_mul, coeff_add, add_apply, hg, hh, add_zero]
    | single n r => simp [single_mul_single, coeff_single, Ne.symm hm]
  funext m
  by_cases hm : m = 0
  · rw [hm, c0]; rfl
  · have := supp w m hm
    rw [hw] at this
    classical
    simpa [X, coeff_sum, coeff_smul, coeff_single, Finsupp.single_apply] using this

/-- If `ℂ₀M` is Frobenius and every right orbit `mG` lies in the left orbit `Gm`, then `Gm = mG`. -/
theorem orbits_eq {M : Type} [MonoidWithZero M] [Fintype M] (F : IsFrobenius (Contracted M))
    (wd : ∀ (m : M) (g : Mˣ), ∃ h : Mˣ, m * g = h * m) (m : M) (g : Mˣ) : ∃ h : Mˣ, g * m = m * h := by
  classical
  have : Fintype Mˣ := Fintype.ofInjective Units.val Units.val_injective
  obtain ⟨f, f0, hf⟩ := form_of_frobenius F
  let R : Submodule ℂ (M → ℂ) :=
    { carrier := {c | c 0 = 0 ∧ ∀ m (g : Mˣ), c (m * g) = c m}
      add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun m g => by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, fun _ _ => rfl⟩
      smul_mem' := fun r a ha => ⟨by simp [ha.1], fun m g => by simp [ha.2]⟩ }
  let L : Submodule ℂ (M → ℂ) :=
    { carrier := {c | c 0 = 0 ∧ ∀ m (g : Mˣ), c (g * m) = c m}
      add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun m g => by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, fun _ _ => rfl⟩
      smul_mem' := fun r a ha => ⟨by simp [ha.1], fun m g => by simp [ha.2]⟩ }
  have LR : L ≤ R := fun c hc => ⟨hc.1, fun m g => by
    obtain ⟨h, e⟩ := wd m g
    rw [e, hc.2]⟩
  let Φ : R →ₗ[ℂ] (L →ₗ[ℂ] ℂ) := LinearMap.mk₂ ℂ
    (fun t u => ∑ m, ∑ n, t.1 m * u.1 n * f (m * n))
    (fun a b c => by simp [add_mul, Finset.sum_add_distrib])
    (fun r a c => by simp [Finset.mul_sum, mul_assoc])
    (fun a b c => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun r a c => by simp [Finset.mul_sum, mul_assoc, mul_left_comm])
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    apply Subtype.ext
    refine hf t.1 t.2.1 fun v => ?_
    by_cases hv : v = 0
    · simp [hv, f0]
    let u : L := ⟨fun n => ∑ k : Mˣ, if (k : M) * v = n then 1 else 0, by
      constructor
      · refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
        rwa [Units.mul_right_eq_zero]
      · intro n g
        change (∑ k : Mˣ, if (k : M) * v = g * n then (1 : ℂ) else 0) = ∑ k : Mˣ, if (k : M) * v = n then 1 else 0
        rw [← Equiv.sum_comp (Equiv.mulLeft g)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_assoc]⟩
    have h1 : ∑ m, ∑ n, t.1 m * u.1 n * f (m * n) = 0 := congrArg (fun φ => φ u) ht
    have h2 : ∑ m, ∑ n, t.1 m * u.1 n * f (m * n) = ∑ k : Mˣ, ∑ m, t.1 m * f (m * (k * v)) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Mˣ))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [u, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have h3 : ∀ k : Mˣ, ∑ m, t.1 m * f (m * (k * v)) = ∑ m, t.1 m * f (m * v) := fun k => by
      rw [← Equiv.sum_comp (Units.mulRight k) (fun m => t.1 m * f (m * v))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Units.mulRight_apply, t.2.2, mul_assoc]
    rw [h2] at h1
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have dim : Module.finrank ℂ R ≤ Module.finrank ℂ L :=
    (LinearMap.finrank_le_finrank_of_injective inj).trans (Subspace.dual_finrank_eq (K := ℂ) (V := L)).le
  have e : L = R := Submodule.eq_of_le_of_finrank_le LR dim
  by_cases hm : m = 0
  · exact ⟨1, by simp [hm]⟩
  let c : M → ℂ := fun n => if ∃ h : Mˣ, n = m * h then 1 else 0
  have cR : c ∈ R := by
    constructor
    · refine ite_eq_right ?_
      rintro ⟨h, e⟩
      exact hm (by simpa using e.symm)
    · intro n g
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨h, e⟩
        exact ⟨h * g⁻¹, by rw [Units.val_mul, ← mul_assoc, ← e, Units.mul_inv_cancel_right]⟩
      · rintro ⟨h, e⟩
        exact ⟨h * g, by rw [Units.val_mul, ← mul_assoc, ← e]⟩
  rw [← e] at cR
  have h1 : c (g * m) = c m := cR.2 m g
  have h2 : c m = 1 := ite_eq_left ⟨1, by simp⟩
  by_contra h
  rw [h2] at h1
  simp [c, h] at h1

/-- Theorem 2.  If the unit group is cyclic, `mG ⊆ Gm` for every `m` (so that `M/G` is well defined), and `ℂ₀M` is
Frobenius, then every `I_χ` is closed under multiplication on both sides. -/
theorem cyclic_ideal {M : Type} [MonoidWithZero M] [Fintype M] [IsCyclic Mˣ]
    (F : IsFrobenius (Contracted M)) (wd : ∀ (m : M) (g : Mˣ), ∃ h : Mˣ, m * g = h * m)
    (χ : Mˣ →* ℂˣ) (a : M) (ha : a ∈ Iχ χ) (x : M) : x * a ∈ Iχ χ ∧ a * x ∈ Iχ χ := by
  obtain ⟨k, hk, hχ⟩ := ha
  refine ⟨⟨k, ?_, hχ⟩, ⟨k, by rw [← mul_assoc, hk], hχ⟩⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Mˣ)
  obtain ⟨h, e⟩ := orbits_eq F wd x g
  obtain ⟨t, rfl⟩ := hg h
  obtain ⟨i, rfl⟩ := hg k
  have s : SemiconjBy x (((g ^ t) ^ i : Mˣ) : M) ((g ^ i : Mˣ) : M) := SemiconjBy.units_zpow_right e.symm i
  have fix : (((g ^ t) ^ i : Mˣ) : M) * a = a := by
    have st : g ^ i ∈ MulAction.stabilizer Mˣ a := hk
    have := Subgroup.zpow_mem _ st t
    rw [← zpow_mul, mul_comm t i, zpow_mul]
    exact this
  rw [← mul_assoc, ← s.eq, mul_assoc, fix]

/-- In a Frobenius `ℂ₀M` two nonzero elements killed on the right by all nonunits lie in one right orbit. -/
lemma annihilators {M : Type} [MonoidWithZero M] [Fintype M] (F : IsFrobenius (Contracted M)) {B C : M}
    (hB : B ≠ 0) (hC : C ≠ 0) (nB : ∀ n, ¬ IsUnit n → B * n = 0) (nC : ∀ n, ¬ IsUnit n → C * n = 0) :
    ∃ h : Mˣ, C = B * h := by
  classical
  have : Fintype Mˣ := Fintype.ofInjective Units.val Units.val_injective
  obtain ⟨f, f0, hf⟩ := form_of_frobenius F
  let i : M → M → ℂ := fun D m => ∑ h : Mˣ, if D * h = m then 1 else 0
  have i0 : ∀ D, D ≠ 0 → i D 0 = 0 := fun D hD =>
    Finset.sum_eq_zero fun h _ => ite_eq_right (by rwa [Units.mul_left_eq_zero])
  have key : ∀ D v, ∑ m, i D m * f (m * v) = ∑ h : Mˣ, f (D * (h * v)) := fun D v => by
    simp only [i, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [mul_assoc]
  have nonunit : ∀ D, (∀ n, ¬ IsUnit n → D * n = 0) → ∀ v, ¬ IsUnit v → ∑ h : Mˣ, f (D * (h * v)) = 0 :=
    fun D hD v hv => Finset.sum_eq_zero fun h _ => by
      rw [hD _ (by rwa [Units.isUnit_units_mul]), f0]
  have unit : ∀ D (v : Mˣ), ∑ h : Mˣ, f (D * (h * v)) = ∑ h : Mˣ, f (D * h) := fun D v => by
    rw [← Equiv.sum_comp (Equiv.mulRight v) (fun h : Mˣ => f (D * h))]
    exact Finset.sum_congr rfl fun h _ => by simp
  have self : ∀ D, i D D ≠ 0 := fun D => by
    have : i D D = ((Finset.univ.filter fun h : Mˣ => D * h = D).card : ℂ) := by simp [i]
    rw [this]
    exact_mod_cast (Finset.card_pos.2 ⟨1, by simp⟩).ne'
  by_contra no
  push Not at no
  have BC : i B C = 0 := Finset.sum_eq_zero fun h _ => ite_eq_right fun e => no h e.symm
  have lin := hf (fun m => (∑ h : Mˣ, f (C * h)) * i B m - (∑ h : Mˣ, f (B * h)) * i C m)
    (by simp [i0 B hB, i0 C hC]) fun v => by
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, key]
      by_cases hv : IsUnit v
      · obtain ⟨v, rfl⟩ := hv
        rw [unit, unit]; ring
      · rw [nonunit B nB v hv, nonunit C nC v hv]; ring
  have sB : ∑ h : Mˣ, f (B * h) = 0 := by
    have := congrFun lin C
    simp only [BC, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (self C)
  have := hf (i B) (i0 B hB) fun v => by
    rw [key]
    by_cases hv : IsUnit v
    · obtain ⟨v, rfl⟩ := hv
      rw [unit, sB]
    · exact nonunit B nB v hv
  exact self B (congrFun this B)

/-- If products of three nonunits vanish and `ℂ₀M` is Frobenius, every `I_χ` is a two-sided ideal.  Known: for
`|G| = 2` this is Proposition 3.21 of the source, and for abelian `G` it is in the public issue cited in the text. -/
theorem ideal_of_cube_zero {M : Type} [MonoidWithZero M] [Fintype M] (F : IsFrobenius (Contracted M))
    (N3 : ∀ m n k : M, ¬ IsUnit m → ¬ IsUnit n → ¬ IsUnit k → m * n * k = 0)
    (χ : Mˣ →* ℂˣ) (a : M) (ha : a ∈ Iχ χ) (x : M) : x * a ∈ Iχ χ ∧ a * x ∈ Iχ χ := by
  obtain ⟨g, hg, hχ⟩ := ha
  refine ⟨?_, ⟨g, by rw [← mul_assoc, hg], hχ⟩⟩
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    refine ⟨v * g * v⁻¹, ?_, by simpa [mul_comm (χ v)] using hχ⟩
    rw [Units.val_mul, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, mul_assoc, hg]
  by_cases hB : x * a = 0
  · exact ⟨g, by simp [hB], hχ⟩
  have ha : ¬ IsUnit a := by
    rintro ⟨v, rfl⟩
    refine hχ ?_
    have : g * v = v := Units.ext hg
    rw [mul_eq_right.1 this, map_one]
  have a0 : a ≠ 0 := fun h => hB (by rw [h, mul_zero])
  have nB : ∀ n, ¬ IsUnit n → x * a * n = 0 := fun n hn => N3 x a n hx ha hn
  obtain ⟨c, hc⟩ : ∃ c, x * a = a * c := by
    by_cases h : ∀ n, ¬ IsUnit n → a * n = 0
    · obtain ⟨v, hv⟩ := annihilators F a0 hB h nB
      exact ⟨v, hv⟩
    · push Not at h
      obtain ⟨n, hn, han⟩ := h
      obtain ⟨v, hv⟩ := annihilators F han hB (fun k hk => N3 a n k ha hn hk) nB
      exact ⟨n * v, by rw [hv, mul_assoc]⟩
  exact ⟨g, by rw [hc, ← mul_assoc, hg], hχ⟩

end OAMD.FrobeniusMonoid
