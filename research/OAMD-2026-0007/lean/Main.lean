import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {x : V → ℝ} {i k : V}

def mono (x : V → ℝ) (R : Finset V) := ∏ i ∈ R, x i
def elem (S : Finset V) (x : V → ℝ) (j : ℕ) :=
  ∑ R ∈ S.powersetCard j, mono x R
def incident (S : Finset V) (x : V → ℝ) (j : ℕ) (i : V) :=
  ∑ R ∈ S.powersetCard j with i ∈ R, mono x R
def share (x : V → ℝ) (i : V) := x i/(1+x i)
def mass (S : Finset V) (x : V → ℝ) := ∑ i ∈ S, share x i
def flow (S : Finset V) (x : V → ℝ) (j : ℕ) :=
  ∑ i ∈ S, (1-share x i)*incident S x j i

theorem splitIncident (hi : i ∈ S) (x : V → ℝ) (j : ℕ) :
    incident S x (j+1) i = x i * elem (S.erase i) x j := by
  unfold incident elem
  rw [mul_sum]
  symm
  refine sum_bij' (fun R _ => insert i R) (fun R _ => R.erase i) ?_ ?_ ?_ ?_ ?_
  · intro R h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    have hn : i ∉ R := fun hh => notMem_erase i S (hs hh)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi
      (hs.trans (erase_subset _ _)),by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
  · intro R h
    obtain ⟨hs,hi'⟩ := mem_filter.mp h
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hsub,by rw [card_erase_of_mem hi',hc]; omega⟩
  · intro R h
    exact erase_insert (fun hh => notMem_erase i S ((mem_powersetCard.mp h).1 hh))
  · intro R h
    exact insert_erase (mem_filter.mp h).2
  · intro R h
    have hn : i ∉ R := fun hh => notMem_erase i S ((mem_powersetCard.mp h).1 hh)
    rw [mono,mono,prod_insert hn]

theorem splitElem (S : Finset V) (x : V → ℝ) (j : ℕ) (i : V) :
    elem S x j = incident S x j i + elem (S.erase i) x j := by
  have he : ((S.powersetCard j).filter (fun R => i ∉ R)) = (S.erase i).powersetCard j := by
    ext R
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨h,hc⟩,hi⟩
      exact ⟨fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction,h ha⟩,hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨⟨h.trans (erase_subset _ _),hc⟩,fun hi => notMem_erase i S (h hi)⟩
  unfold elem incident
  rw [← he, sum_filter_add_sum_filter_not]

theorem incidentSum (S : Finset V) (x : V → ℝ) (j : ℕ) :
    ∑ i ∈ S, incident S x j i = (j:ℝ) * elem S x j := by
  unfold incident elem
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro R h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  rw [← sum_filter,show S.filter (fun i => i ∈ R) = R by ext; simp; grind,
      sum_const,hc,nsmul_eq_mul]

#print axioms splitIncident
#print axioms splitElem
#print axioms incidentSum
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {x : V → ℝ} {i k : V}

omit [DecidableEq V] in
theorem elemNN (hx : ∀ i ∈ S, 0 ≤ x i) (j : ℕ) :
    0 ≤ elem S x j := by
  exact sum_nonneg fun R h => prod_nonneg fun i hi => hx i ((mem_powersetCard.mp h).1 hi)

theorem flowStep (hx : ∀ i ∈ S, 0 ≤ x i) (j : ℕ) :
    flow S x (j+1) = flow S x j + (mass S x-j)*elem S x j := by
  have hf (i) (hi : i ∈ S) :
      (1-share x i)*incident S x (j+1) i =
        share x i * (elem S x j - incident S x j i) := by
    rw [splitIncident hi,splitElem S x j i,add_sub_cancel_left]
    have hh : 0 < 1+x i := by linarith [hx i hi]
    unfold share
    field_simp
    ring
  unfold flow mass
  rw [sum_congr rfl hf]
  simp only [mul_sub,sub_mul,one_mul,sum_sub_distrib,← sum_mul,incidentSum]
  ring

theorem incidentMono (hx : ∀ i ∈ S, 0 ≤ x i) (hi : i ∈ S) (hk : k ∈ S)
    (h : x i ≤ x k) (s : ℕ) : incident S x s i ≤ incident S x s k := by
  cases s with
  | zero => simp [incident, sum_filter]
  | succ j =>
    rw [splitIncident hi,splitIncident hk]
    by_cases he : i=k
    · rw [he]
    rw [splitElem (S.erase i) x j k,splitElem (S.erase k) x j i,erase_right_comm]
    have hn : 0 ≤ elem ((S.erase k).erase i) x j :=
      elemNN (fun a ha => hx a (mem_of_mem_erase (mem_of_mem_erase ha))) _
    have hle := mul_le_mul_of_nonneg_right h hn
    cases j with
    | zero =>
      have hh (T : Finset V) (a : V) : incident T x 0 a=0 := by simp [incident, sum_filter]
      rw [hh,hh,zero_add]
      exact hle
    | succ l =>
      rw [splitIncident (mem_erase.mpr ⟨Ne.symm he,hk⟩),
          splitIncident (mem_erase.mpr ⟨he,hi⟩),erase_right_comm (a:=i) (b:=k)]
      linarith only [hle]

#print axioms flowStep
#print axioms incidentMono
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {x : V → ℝ} {i k : V}

theorem correlated (hx : ∀ i ∈ S, 0 ≤ x i) (s : ℕ) :
    mass S x * ((s:ℝ) * elem S x s) ≤
      S.card * ∑ i ∈ S, share x i * incident S x s i := by
  let f := share x
  let g := incident S x s
  have hm (i) (hi : i ∈ S) (k) (hk : k ∈ S) (h : x i ≤ x k) :
      0 ≤ (f i - f k)*(g i - g k) := by
    have hh : f i ≤ f k := by
      unfold f share
      rw [div_le_div_iff₀ (by linarith [hx i hi]) (by linarith [hx k hk])]
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh)
      (sub_nonpos.mpr (incidentMono hx hi hk h s))
  have hp (i) (hi : i ∈ S) (k) (hk : k ∈ S) :
      0 ≤ (f i-f k)*(g i-g k) := by
    rcases le_total (x i) (x k) with h|h
    · exact hm i hi k hk h
    · linarith only [hm k hk i hi h]
  have h := sum_nonneg (s:=S) (fun i hi => sum_nonneg (s:=S) (hp i hi))
  simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_mul,← mul_sum] at h
  rw [← incidentSum]
  change (∑ i ∈ S, f i)*(∑ i ∈ S, g i) ≤ (S.card:ℝ)*∑ i ∈ S, f i*g i
  linarith only [h]

theorem terminal (hx : ∀ i ∈ S, 0 ≤ x i) (hm : 1 ≤ mass S x) (s : ℕ) :
    flow S x s ≤ (s:ℝ)*(1-1/(S.card:ℝ))*elem S x s := by
  have hs : 0 < (S.card:ℝ) := by
    have : S.Nonempty := by
      by_contra! he
      simp [mass,he] at hm; linarith
    exact_mod_cast card_pos.mpr this
  have h := correlated hx s
  have hle := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (Nat.cast_nonneg s) (elemNN hx s))
  unfold flow
  simp only [sub_mul,one_mul,sum_sub_distrib,incidentSum]
  field_simp
  linarith only [h,hle]

theorem reach (hx : ∀ i ∈ S, 0 ≤ x i) (hm : 1 ≤ mass S x)
    (s : ℕ) (hs : 2 ≤ s) :
    1 ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*elem S x j) + flow S x s := by
  induction s,hs using Nat.le_induction with
  | base =>
    have h1 : flow S x 1 = mass S x := by
      have hz : flow S x 0 = 0 := by simp [flow,incident,sum_filter]
      have h0 : elem S x 0 = 1 := by simp [elem,mono]
      simpa [hz,h0] using flowStep hx 0
    simp only [Ico_self,sum_empty,zero_add]
    rw [flowStep hx 1,h1,Nat.cast_one]
    exact le_add_of_le_of_nonneg hm (mul_nonneg (sub_nonneg.mpr hm) (elemNN hx _))
  | succ j hj ih =>
    rw [sum_Ico_succ_top hj,flowStep hx j]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr hm) (elemNN hx j)]

theorem cliqueBound (hx : ∀ i ∈ S, 0 ≤ x i) (hm : 1 ≤ mass S x)
    {s : ℕ} (hs : 2 ≤ s) :
    1 ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*elem S x j)
       + s*(1-1/(S.card:ℝ))*elem S x s :=
  le_trans (reach hx hm s hs) (add_le_add le_rfl (terminal hx hm s))

#print axioms correlated
#print axioms terminal
#print axioms reach
#print axioms cliqueBound
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {x : V → ℝ} {i k : V}

omit [DecidableEq V] in
theorem sharesEnough (hx : ∀ i ∈ S, 0 ≤ x i) (z : V → ℝ)
    (hp : 0 < ∑ i ∈ S, x i * z i^2)
    (hq : (∑ i ∈ S, x i*(1+x i)*z i^2) ≤ (∑ i ∈ S, x i*z i)^2) :
    1 ≤ mass S x := by
  let L := ∑ i ∈ S, x i*z i
  have hl : 0 < L^2 := by
    apply lt_of_lt_of_le _ hq
    apply lt_of_lt_of_le hp
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_nonneg (sq_nonneg (x i)) (sq_nonneg (z i))]
  have hh (i) (hi : i ∈ S) :
      0 ≤ L^2*share x i - 2*L*(x i*z i) + x i*(1+x i)*z i^2 := by
    have hn : 0 < 1+x i := by linarith [hx i hi]
    unfold share
    field_simp
    nlinarith only [mul_nonneg (hx i hi) (sq_nonneg (L-(1+x i)*z i))]
  have hh' := sum_nonneg hh
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hh'
  change 0 ≤ L^2*mass S x-2*L*L+_ at hh'
  change _ ≤ L^2 at hq
  apply le_of_mul_le_mul_left _ hl
  linarith only [hh',hq]

#print axioms sharesEnough
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def completeOn (E : V → V → Prop) (R : Finset V) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → E a b

def valid (E : V → V → Prop) : Prop :=
  (∀ a, ¬ E a a) ∧ (∀ i j, E i j → E j i)

def away (a b : V) (x y : V → ℝ) := ∀ i, i ≠ a → i ≠ b → y i = x i

def affinePair (p : Prop) (a b : V) (x : V → ℝ) (F : (V → ℝ) → ℝ) :=
  ∃ A B C : ℝ, (p → 0 ≤ A ∧ 0 ≤ B) ∧ ∀ y, away a b x y → F y = A*y a+B*y b+C

omit [DecidableEq V] in
theorem combine {p : Prop} {F G : (V → ℝ) → ℝ}
    (hf : affinePair p a b x F) (hg : affinePair p a b x G) :
    affinePair p a b x (fun y => F y + G y) := by
  obtain ⟨A,B,C,h,hf⟩ := hf
  obtain ⟨D,J,K,h',hg⟩ := hg
  exact ⟨A+D,B+J,C+K,fun hp => ⟨add_nonneg (h hp).1 (h' hp).1,
    add_nonneg (h hp).2 (h' hp).2⟩,fun y hy => by dsimp only; rw [hf y hy,hg y hy]; ring⟩

omit [DecidableEq V] in
theorem combineSum {ι : Type} {I : Finset ι} {p : Prop} {F : ι → (V → ℝ) → ℝ}
    (hf : ∀ i ∈ I, affinePair p a b x (F i)) :
    affinePair p a b x (fun y => ∑ i ∈ I, F i y) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp,by simp⟩
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact combine (hf i (mem_insert_self _ _)) (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

omit [DecidableEq V] in
theorem constantPair {p : Prop} (c : ℝ) : affinePair p a b x (fun _ => c) :=
  ⟨0,0,c,by simp,by simp⟩

theorem linearMono {p : Prop} {R : Finset V} {c : ℝ}
    (h : a ∈ R → b ∉ R) (hc : p → 0 ≤ c) (hx : ∀ i ∈ R, 0 ≤ x i) :
    affinePair p a b x (fun y => c*mono y R) := by
  have he (T : Finset V) (ha : a ∉ T) (hb : b ∉ T) (y : V → ℝ) (hy : away a b x y) :
      mono y T = mono x T := by
    exact prod_congr rfl (fun i hi => hy i (by rintro rfl; contradiction)
      (by rintro rfl; contradiction))
  have hn (i : V) : 0 ≤ mono x (R.erase i) :=
    prod_nonneg (fun j hj => hx _ (mem_of_mem_erase hj))
  by_cases ha : a ∈ R
  · refine ⟨c*mono x (R.erase a),0,0,fun hp => ⟨mul_nonneg (hc hp) (hn a),le_rfl⟩,?_⟩
    intro y hy
    rw [← he _ (notMem_erase _ _) (fun m => h ha (mem_of_mem_erase m)) y hy]
    dsimp only [mono]
    rw [← mul_prod_erase R y ha]
    ring
  by_cases hb : b ∈ R
  · refine ⟨0,c*mono x (R.erase b),0,fun hp => ⟨le_rfl,mul_nonneg (hc hp) (hn b)⟩,?_⟩
    intro y hy
    rw [← he _ (fun m => ha (mem_of_mem_erase m)) (notMem_erase _ _) y hy]
    dsimp only [mono]
    rw [← mul_prod_erase R y hb]
    ring
  exact ⟨0,0,c*mono x R,by simp,fun y hy => by simp [he R ha hb y hy]⟩

def poly (U : Finset V) (E : V → V → Prop) (c : Finset V → ℝ) (j : ℕ) (x : V → ℝ) :=
  ∑ R ∈ U.powersetCard j, @ite ℝ (completeOn E R) (Classical.propDecidable _)
    (c R * mono x R) 0

theorem polyAffine {c : Finset V → ℝ} (hc : ∀ R, 0 ≤ c R)
    (hx : ∀ i ∈ U, 0 ≤ x i) (hn : ¬E a b) (hab : a ≠ b) (j : ℕ) :
    affinePair True a b x (poly U E c j) := by
  classical
  unfold poly
  refine combineSum (F:=fun R y => if completeOn E R then c R * mono y R else 0) ?_
  intro R hR
  by_cases h : completeOn E R
  · simp only [ite_eq_left h]
    exact linearMono (fun ha hb => hn (h a ha b hb hab)) (fun _ => hc R)
      (fun i hi => hx _ ((mem_powersetCard.mp hR).1 hi))
  · simp only [ite_eq_right h]
    exact constantPair _

#print axioms polyAffine
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def cross (E : V → V → Prop) (z : V → ℝ) (i j : V) (x : V → ℝ) :=
  @ite ℝ (E i j) (Classical.propDecidable _) (x i*z i*(x j*z j)) 0
def energy (U : Finset V) (z x : V → ℝ) := ∑ i ∈ U, x i*z i^2
def slack (U : Finset V) (E : V → V → Prop) (z x : V → ℝ) :=
  (∑ i ∈ U, ∑ j ∈ U, cross E z i j x) + ∑ i ∈ U, -(z i^2)*x i

theorem slackAffine (he : valid E) (hx : ∀ i ∈ U, 0 ≤ x i)
    (hn : ¬ E a b) (hab : a ≠ b) (z : V → ℝ) :
    affinePair False a b x (slack U E z) := by
  classical
  unfold slack
  apply combine
  · refine combineSum (F:=fun i y => ∑ j ∈ U, cross E z i j y) ?_
    intro i hi
    refine combineSum (F:=fun j => cross E z i j) ?_
    intro j hj
    by_cases h : E i j
    · have hij : i ≠ j := by rintro rfl; exact he.1 _ h
      have hpair : a ∈ ({i,j} : Finset V) → b ∉ ({i,j} : Finset V) := by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl) (rfl|rfl) <;> first | contradiction | exact hn (he.2 _ _ h)
      have hpos : ∀ k ∈ ({i,j} : Finset V), 0 ≤ x k := by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact hx _ hi
        · exact hx _ hj
      have eq : cross E z i j = fun y => (z i*z j)*mono y {i,j} := by
        funext y
        simp [cross,h,mono,hij]
        ring
      rw [eq]
      exact linearMono hpair (fun h => h.elim) hpos
    · have eq : cross E z i j = fun _ => 0 := by funext y; simp [cross,h]
      rw [eq]
      exact constantPair _
  · refine combineSum (F:=fun i (y : V → ℝ) => -(z i^2)*y i) ?_
    intro i hi
    have h : a ∈ ({i} : Finset V) → b ∉ ({i} : Finset V) := by
      simp only [mem_singleton]
      exact fun h₁ h₂ => hab (h₁.trans h₂.symm)
    simpa [mono] using linearMono (p:=False) (c:= -(z i^2)) (x:=x) h
      (fun h => h.elim) (by simpa using hx i hi)

omit [DecidableEq V] in
theorem endpoint {p q A B L M : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hl : 0 ≤ L) (hm : 0 ≤ M) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ (u=0 ∨ v=0) ∧
      A*p+B*q ≤ A*u+B*v ∧ L*u+M*v ≤ L*p+M*q := by
  rcases le_or_gt A 0 with h|h
  · exact ⟨0,q,le_rfl,hq.le,Or.inl rfl,by nlinarith,by nlinarith⟩
  rcases le_or_gt B 0 with k|k
  · exact ⟨p,0,hp.le,le_rfl,Or.inr rfl,by nlinarith,by nlinarith⟩
  rcases le_total (L*B) (M*A) with hc|hc
  · refine ⟨p+B*q/A,0,by positivity,le_rfl,Or.inr rfl,?_,?_⟩
    · field_simp; linarith
    · field_simp; nlinarith only [mul_le_mul_of_nonneg_right hc hq.le]
  · refine ⟨0,q+A*p/B,le_rfl,by positivity,Or.inl rfl,?_,?_⟩
    · field_simp; linarith
    · field_simp; nlinarith only [mul_le_mul_of_nonneg_right hc hp.le]

#print axioms slackAffine
#print axioms endpoint
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def supp (U : Finset V) (x : V → ℝ) := U.filter (fun i => 0 < x i)
variable {z : V → ℝ}

omit [DecidableEq V] in
theorem slackEq (U : Finset V) (E : V → V → Prop) (z x : V → ℝ) :
    slack U E z x = (∑ i ∈ U, ∑ j ∈ U, cross E z i j x) - energy U z x := by
  simp only [slack,energy,neg_mul,sum_neg_distrib,sub_eq_add_neg]
  congr 2
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [DecidableEq V] in
theorem liveEdge (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x) :
    ∃ i ∈ U, ∃ j ∈ U, E i j ∧ x i*z i ≠ 0 ∧ x j*z j ≠ 0 := by
  classical
  by_contra! h
  have hz (i) (hi : i ∈ U) (j) (hj : j ∈ U) : cross E z i j x = 0 := by
    by_cases he : E i j
    · by_cases hne : x i*z i = 0
      · simp [cross,hne]
      · simp [cross,h i hi j hj he hne]
    · simp [cross,he]
  rw [slackEq,sum_eq_zero (fun i hi => sum_eq_zero (hz i hi))] at hq
  linarith

omit [DecidableEq V] in
theorem leftOver (he : valid E) (hn : ¬E a b)
    (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x) :
    ∃ k ∈ U, k ≠ a ∧ k ≠ b ∧ x k*z k ≠ 0 := by
  obtain ⟨i,hi,j,hj,hij,h₁,h₂⟩ := liveEdge hp hq
  by_cases t : i ≠ a ∧ i ≠ b
  · exact ⟨i,hi,t.1,t.2,h₁⟩
  by_cases t' : j ≠ a ∧ j ≠ b
  · exact ⟨j,hj,t'.1,t'.2,h₂⟩
  have hne : i ≠ j := by rintro rfl; exact he.1 _ hij
  have hji := he.2 _ _ hij
  grind

omit [DecidableEq V] in
theorem keepEnergy {y : V → ℝ} (he : valid E) (hn : ¬E a b)
    (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x)
    (hy : ∀ i ∈ U, 0 ≤ y i) (ha : away a b x y) :
    0 < energy U z y := by
  obtain ⟨k,hk,hu,hv,ht⟩ := leftOver he hn hp hq
  rw [← ha k hu hv] at ht
  have h : 0 < y k := lt_of_le_of_ne (hy k hk) (Ne.symm (left_ne_zero_of_mul ht))
  exact sum_pos' (fun i hi => mul_nonneg (hy i hi) (sq_nonneg _))
    ⟨k,hk,mul_pos h (sq_pos_of_ne_zero (right_ne_zero_of_mul ht))⟩

theorem compress {x : V → ℝ} {F : (V → ℝ) → ℝ}
    (he : valid E)
    (hf : ∀ w, (∀ i ∈ U, 0 ≤ w i) → ∀ i j, ¬ E i j → i ≠ j → affinePair True i j w F)
    (hx : ∀ i ∈ U, 0 ≤ x i) (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x) :
    ∃ y : V → ℝ, (∀ i ∈ U, 0 ≤ y i) ∧ 0 < energy U z y ∧ 0 ≤ slack U E z y ∧
       completeOn E (supp U y) ∧ F y ≤ F x := by
  classical
  by_cases h : completeOn E (supp U x)
  · exact ⟨x,hx,hp,hq,h,le_rfl⟩
  unfold completeOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,hne,hn⟩ := h
  obtain ⟨A,B,C,_,ha⟩ := slackAffine he hx hn hne z
  obtain ⟨L,M,N,hl,hm⟩ := hf x hx i j hn hne
  obtain ⟨u,v,hu,hv,h0,hs,hf'⟩ := endpoint (A:=A) (B:=B)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 (hl trivial).1 (hl trivial).2
  let w := fun k => if k=i then u else if k=j then v else x k
  have wi : w i = u := by simp [w]
  have wj : w j = v := by simp [w,Ne.symm hne]
  have hw : away i j x w := by intro k ki kj; simp [w,ki,kj]
  have hw' : away i j x x := fun _ _ _ => rfl
  have hw0 (k) (hk : k ∈ U) : 0 ≤ w k := by
    unfold w
    split_ifs <;> first | assumption | exact hx k hk
  have hwq : 0 ≤ slack U E z w := by
    rw [ha w hw,wi,wj]
    rw [ha x hw'] at hq
    linarith only [hs,hq]
  have hwf : F w ≤ F x := by
    rw [hm w hw,hm x hw',wi,wj]
    exact add_le_add hf' le_rfl
  have hsub : supp U w ⊂ supp U x := by
    constructor
    · intro k hk
      by_cases ki : k=i
      · exact ki.symm ▸ hi
      by_cases kj : k=j
      · exact kj.symm ▸ hj
      obtain ⟨hk',ht⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk',by rw [← hw k ki kj]; exact ht⟩
    · intro hle
      rcases h0 with h0|h0
      · have := (mem_filter.mp (hle hi)).2; simp [wi,h0] at this
      · have := (mem_filter.mp (hle hj)).2; simp [wj,h0] at this
  obtain ⟨y,hy,hyp,hyq,hyc,hyf⟩ :=
    compress (x:=w) he hf hw0 (keepEnergy he hn hp hq hw0 hw) hwq
  exact ⟨y,hy,hyp,hyq,hyc,hyf.trans hwf⟩
termination_by (supp U x).card
decreasing_by exact card_lt_card hsub

#print axioms compress
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

variable {z : V → ℝ}

theorem cliqueMass (he : valid E) (hc : completeOn E (supp U x))
    (hx : ∀ i ∈ U, 0 ≤ x i) (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x) :
    1 ≤ mass (supp U x) x := by
  classical
  have hrow (i) (hi : i ∈ U) (j) (hj : j ∈ U) :
      cross E z i j x = x i*z i*(x j*z j) - (if i=j then (x i*z i)^2 else 0) := by
    by_cases h : i=j
    · subst j
      simp [cross,he.1,pow_two]
    by_cases hij : E i j
    · simp [cross,h,hij]
    have hz : x i = 0 ∨ x j = 0 := by
      by_contra! hne
      exact hij (hc i (mem_filter.mpr ⟨hi,lt_of_le_of_ne (hx i hi) (Ne.symm hne.1)⟩)
        j (mem_filter.mpr ⟨hj,lt_of_le_of_ne (hx j hj) (Ne.symm hne.2)⟩) h)
    rcases hz with h0|h0 <;> simp [cross,h,hij,h0]
  have hr (i) (hi : i ∈ U) : (∑ j ∈ U, cross E z i j x) =
      x i*z i*(∑ j ∈ U, x j*z j) - (x i*z i)^2 := by
    rw [sum_congr rfl (hrow i hi),sum_sub_distrib,← mul_sum]
    simp [hi]
  rw [slackEq,sum_congr rfl hr,sum_sub_distrib,← sum_mul] at hq
  have hm : 1 ≤ mass U x := by
    apply sharesEnough hx z hp
    have eq (i) : x i*(1+x i)*z i^2 = x i*z i^2 + (x i*z i)^2 := by ring
    simp_rw [eq]
    rw [sum_add_distrib]
    unfold energy at hq
    linarith only [hq]
  have hh : mass (supp U x) x = mass U x := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have hz := le_antisymm (le_of_not_gt (fun hh => h (mem_filter.mpr ⟨hi,hh⟩))) (hx i hi)
    simp [share,hz]
  exact hh.symm ▸ hm

omit [DecidableEq V] in
theorem localNN (k : ℕ) : 0 ≤ 1-1/(k:ℝ) := by
  by_cases hk : k=0
  · simp [hk]
  have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh |>.trans
    (by norm_num))

def cost (U : Finset V) (E : V → V → Prop) (c : Finset V → ℕ) (s : ℕ) (x : V → ℝ) :=
  (∑ j ∈ Ico 2 s, poly U E (fun _ => (j:ℝ)-1) j x) +
    poly U E (fun R => s*(1-1/(c R:ℝ))) s x

theorem costAffine (hx : ∀ i ∈ U, 0 ≤ x i)
    (hn : ¬E a b) (hab : a ≠ b) (c : Finset V → ℕ) (s : ℕ) :
    affinePair True a b x (cost U E c s) := by
  unfold cost
  apply combine
  · refine combineSum (F:= fun (j : ℕ) => poly U E (fun _ => (j:ℝ)-1) j) ?_
    intro j hj
    have hh : 1 ≤ j := by have := (mem_Ico.mp hj).1; omega
    apply polyAffine _ hx hn hab
    exact fun _ => sub_nonneg.mpr (by exact_mod_cast hh)
  · exact polyAffine (fun R => mul_nonneg (Nat.cast_nonneg _) (localNN _)) hx hn hab _

omit [DecidableEq V] in
theorem polyOnClique {c : Finset V → ℝ} {L : ℝ} (hx : ∀ i ∈ U, 0 ≤ x i)
    (hc : completeOn E (supp U x)) {j : ℕ}
    (hl : ∀ R ∈ (supp U x).powersetCard j, L ≤ c R) :
    L*elem (supp U x) x j ≤ poly U E c j x := by
  classical
  have ht : supp U x ⊆ U := filter_subset _ _
  unfold poly elem
  rw [mul_sum,← sum_subset (powersetCard_mono ht)]
  · apply sum_le_sum
    intro R hR
    have hh := (mem_powersetCard.mp hR).1
    have h : completeOn E R := fun i hi k hk => hc i (hh hi) k (hh hk)
    rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (hl R hR) (prod_nonneg (fun i hi => hx i (ht (hh hi))))
  · intro R hr hn
    obtain ⟨hi,hj⟩ := mem_powersetCard.mp hr
    have h : ¬ R ⊆ supp U x := fun he => hn (mem_powersetCard.mpr ⟨he,hj⟩)
    obtain ⟨i,hi',hh⟩ := not_subset.mp h
    have hz : x i=0 := le_antisymm (le_of_not_gt
      (fun he => hh (mem_filter.mpr ⟨hi hi',he⟩))) (hx i (hi hi'))
    have heq : mono x R = 0 := prod_eq_zero hi' hz
    simp [heq]

#print axioms cliqueMass
#print axioms costAffine
#print axioms polyOnClique
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def controls (U : Finset V) (E : V → V → Prop) (c : Finset V → ℕ) : Prop :=
  ∀ T ⊆ U, completeOn E T → ∀ R ⊆ T, T.card ≤ c R

theorem weightedBound {z : V → ℝ} (he : valid E) (hx : ∀ i ∈ U, 0 ≤ x i)
    (hp : 0 < energy U z x) (hq : 0 ≤ slack U E z x)
    {s : ℕ} (hs : 2 ≤ s) {c : Finset V → ℕ} (hc : controls U E c) :
    1 ≤ cost U E c s x := by
  obtain ⟨y,hy,hyp,hyq,hyk,hcost⟩ := compress (F:=cost U E c s) he
    (fun _ hw _ _ hn hne => costAffine hw hn hne _ _) hx hp hq
  apply le_trans _ hcost
  have hm := cliqueMass he hyk hy hyp hyq
  have ht : supp U y ⊆ U := filter_subset _ _
  have hh : 0 < (↑(supp U y).card:ℝ) := by
    have hn : (supp U y).Nonempty := by
      by_contra! h
      simp [mass,h] at hm
      linarith
    exact_mod_cast card_pos.mpr hn
  apply le_trans (cliqueBound (fun i hi => hy i (ht hi)) hm hs)
  apply add_le_add
  · exact sum_le_sum (fun i _ => polyOnClique hy hyk (fun _ _ => le_rfl))
  · apply polyOnClique hy hyk
    intro R hR
    have hl : (↑(supp U y).card:ℝ) ≤ c R := by
      exact_mod_cast hc _ ht hyk R (mem_powersetCard.mp hR).1
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (one_div_le_one_div_of_le hh hl) 1) (Nat.cast_nonneg _)

def nbr (U : Finset V) (E : V → V → Prop) (z : V → ℝ) (i : V) :=
  ∑ j ∈ U, @ite ℝ (E i j) (Classical.propDecidable _) (z j) 0

omit [DecidableEq V] in
theorem eigenFeasible {z : V → ℝ} {r : ℝ} (hr : 0 < r)
    (hz : ∃ i ∈ U, z i ≠ 0) (hv : ∀ i ∈ U, nbr U E z i = r*z i) :
    0 < energy U z (fun _ => 1/r) ∧ 0 ≤ slack U E z (fun _ => 1/r) := by
  classical
  constructor
  · obtain ⟨i,hi,hn⟩ := hz
    exact sum_pos' (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
      ⟨i,hi,mul_pos (by positivity) (sq_pos_of_ne_zero hn)⟩
  rw [slackEq]
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro i hi
  have hrow : (∑ j ∈ U, cross E z i j (fun _ => 1/r)) =
      1/r*z i*(1/r*nbr U E z i) := by
    unfold nbr
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : E i j <;> simp [cross,h]
  rw [hrow,hv _ hi]
  exact le_of_eq (by field_simp)

#print axioms weightedBound
#print axioms eigenFeasible
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def cliques (U : Finset V) (E : V → V → Prop) (j : ℕ) :=
  @Finset.filter _ (completeOn E) (fun _ => Classical.propDecidable _) (U.powersetCard j)

def maxSize (U : Finset V) (E : V → V → Prop) (R : Finset V) : ℕ := by
  classical
  exact (U.powerset.filter (fun T => completeOn E T ∧ R ⊆ T)).sup Finset.card

theorem maxControls (U : Finset V) (E : V → V → Prop) :
    controls U E (maxSize U E) := by
  classical
  intro T ht he R hr
  unfold maxSize
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ht,he,hr⟩)

omit [DecidableEq V] in
theorem scale (U : Finset V) (E : V → V → Prop) (j : ℕ) (c : Finset V → ℝ)
    {r : ℝ} (hr : 0 < r) {s : ℕ} (h : j ≤ s) :
    poly U E c j (fun _ => 1/r) * r^s =
      (∑ R ∈ cliques U E j, c R)*r^(s-j) := by
  classical
  unfold cliques poly
  rw [sum_filter,sum_mul,sum_mul]
  apply sum_congr rfl
  intro R hR
  have hj := (mem_powersetCard.mp hR).2
  by_cases hc : completeOn E R
  · rw [ite_eq_left hc,ite_eq_left hc]
    unfold mono
    rw [prod_const,hj,div_pow,one_pow,← Nat.sub_add_cancel h,pow_add,Nat.add_sub_cancel]
    field_simp
  · simp [hc]

theorem localEigenvalue {z : V → ℝ} {r : ℝ} (he : valid E) (hr : 0 ≤ r)
    (hz : ∃ i ∈ U, z i ≠ 0) (hv : ∀ i ∈ U, nbr U E z i = r*z i)
    {s : ℕ} (hs : 2 ≤ s) :
    r^s ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(cliques U E j).card*r^(s-j)) +
      ∑ R ∈ cliques U E s, (s:ℝ)*(1-1/(maxSize U E R:ℝ)) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [zero_pow (by omega : s ≠ 0)]
    apply add_nonneg
    · apply sum_nonneg
      intro j hj
      have hj' : 1 ≤ (j:ℝ) := by
        exact_mod_cast (show 1 ≤ j by have := (mem_Ico.mp hj).1; omega)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hj') (Nat.cast_nonneg _)) (by positivity)
    · exact sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (localNN _))
  obtain ⟨hp,hq⟩ := eigenFeasible h hz hv
  have hh := weightedBound he (fun i _ => div_nonneg zero_le_one h.le) hp hq hs (maxControls U E)
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ r^s by positivity)
  unfold cost at hm
  rw [one_mul,add_mul,sum_mul,scale _ _ _ _ h le_rfl,Nat.sub_self,pow_zero,mul_one] at hm
  apply le_trans hm
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro j hj
  rw [scale _ _ _ _ h (mem_Ico.mp hj).2.le,sum_const,nsmul_eq_mul,mul_comm ((cliques U E j).card:ℝ)]

#print axioms maxControls
#print axioms scale
#print axioms localEigenvalue
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

def normSq (U : Finset V) (z : V → ℝ) := ∑ i ∈ U, z i^2
def adjForm (U : Finset V) (E : V → V → Prop) (z : V → ℝ) :=
  ∑ i ∈ U, z i*nbr U E z i
def isRadius (U : Finset V) (E : V → V → Prop) (r : ℝ) :=
  0 ≤ r ∧ (∀ z, adjForm U E z ≤ r*normSq U z) ∧
    ∃ z, 0 < normSq U z ∧ adjForm U E z = r*normSq U z

omit [DecidableEq V] in
theorem radiusFeasible {r : ℝ} (hr : 0 < r) (hs : isRadius U E r) :
    ∃ z, 0 < energy U z (fun _ => 1/r) ∧ 0 ≤ slack U E z (fun _ => 1/r) := by
  classical
  obtain ⟨z,hz,ha⟩ := hs.2.2
  have he : energy U z (fun _ => 1/r) = 1/r*normSq U z := by
    unfold energy normSq
    rw [mul_sum]
  refine ⟨z,by rw [he]; positivity,?_⟩
  rw [slackEq,he]
  have hi (i : V) : (∑ j ∈ U, cross E z i j (fun _ => 1/r)) =
      (1/r)^2*(z i*nbr U E z i) := by
    unfold nbr
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : E i j <;> simp [cross,h]; ring
  simp_rw [hi]
  rw [← mul_sum,← adjForm,ha]
  apply sub_nonneg.mpr
  exact le_of_eq (by field_simp)

theorem localSpectral {r : ℝ} (he : valid E) (hr : isRadius U E r)
    {s : ℕ} (hs : 2 ≤ s) :
    r^s ≤ (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(cliques U E j).card*r^(s-j)) +
      ∑ R ∈ cliques U E s, (s:ℝ)*(1-1/(maxSize U E R:ℝ)) := by
  rcases hr.1.eq_or_lt with h|h
  · subst r
    rw [zero_pow (by omega : s ≠ 0)]
    apply add_nonneg
    · apply sum_nonneg
      intro j hj
      have hj' : 1 ≤ (j:ℝ) := by
        exact_mod_cast (show 1 ≤ j by have := (mem_Ico.mp hj).1; omega)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hj') (Nat.cast_nonneg _)) (by positivity)
    · exact sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (localNN _))
  obtain ⟨z,hp,hq⟩ := radiusFeasible h hr
  have hh := weightedBound he (fun _ _ => div_nonneg zero_le_one h.le) hp hq hs (maxControls U E)
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ r^s by positivity)
  unfold cost at hm
  rw [one_mul,add_mul,sum_mul,scale _ _ _ _ h le_rfl,Nat.sub_self,pow_zero,mul_one] at hm
  apply le_trans hm
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro j hj
  rw [scale _ _ _ _ h (mem_Ico.mp hj).2.le,sum_const,nsmul_eq_mul,
    mul_comm ((cliques U E j).card:ℝ)]

omit [DecidableEq V] in
theorem fullForm (U : Finset V) (z : V → ℝ) :
    adjForm U Ne z = (∑ i ∈ U, z i)^2 - normSq U z := by
  classical
  have hn (i) (hi : i ∈ U) : nbr U Ne z i = (∑ j ∈ U, z j) - z i := by
    have hf (j) : (@ite ℝ (Ne i j) (Classical.propDecidable _) (z j) 0) = z j - (if i=j then z j else 0) := by
      by_cases h : i=j <;> simp [h]
    unfold nbr
    simp_rw [hf]
    rw [sum_sub_distrib]
    simp [hi]
  unfold adjForm normSq
  rw [sum_congr rfl (show ∀ i ∈ U, z i*nbr U Ne z i =
    z i*((∑ j ∈ U, z j)-z i) from fun i hi => by rw [hn i hi])]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,pow_two]

omit [DecidableEq V] in
theorem fullRadius (hu : 1 ≤ U.card) : isRadius U Ne ((U.card:ℝ)-1) := by
  have h1 : (1:ℝ) ≤ U.card := by exact_mod_cast hu
  refine ⟨sub_nonneg.mpr h1,?_,fun _ => 1,?_,?_⟩
  · intro z
    rw [fullForm]
    have hh := sum_nonneg (s:=U) (fun i _ => sum_nonneg (s:=U) (fun j _ =>
      sq_nonneg (z i-z j)))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← sum_mul,← mul_sum] at hh
    unfold normSq
    linarith only [hh]
  · simp only [normSq,one_pow,sum_const,nsmul_eq_mul,mul_one]; linarith
  · rw [fullForm]
    simp [normSq]
    ring

#print axioms localSpectral
#print axioms fullRadius
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

omit [DecidableEq V] in
theorem fullCliques (U : Finset V) (j : ℕ) :
    cliques U Ne j = U.powersetCard j := by
  classical
  unfold cliques
  exact filter_true_of_mem (fun _ _ _ _ _ _ h => h)

theorem fullMax {R : Finset V} (h : R ⊆ U) :
    maxSize U Ne R = U.card := by
  classical
  apply le_antisymm
  · unfold maxSize
    apply Finset.sup_le
    intro T hT
    exact card_le_card (mem_powerset.mp (mem_filter.mp hT).1)
  exact maxControls U Ne U (Subset.refl _) (fun _ _ _ _ h => h) R h

theorem fullEq {n s : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) :
    ((n:ℝ)-1)^s =
      (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(n.choose j:ℝ)*((n:ℝ)-1)^(s-j)) +
        s*(1-1/(n:ℝ))*(n.choose s:ℝ) := by
  have hb : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have step (j : ℕ) (hj : j ≤ n) :
      (n.choose (j+1):ℝ)*(j+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] at h
    exact h
  induction s,hs using Nat.le_induction with
  | base =>
    have h := step 1 (by omega)
    norm_num only [Nat.choose_one_right,Nat.cast_one,one_add_one_eq_two] at h
    rw [Ico_self,sum_empty,zero_add]
    push_cast
    field_simp
    linear_combination -(n-1 : ℝ)*h
  | succ j hj ih =>
    have h := step j (by omega)
    have hh := ih (by omega)
    have head : (∑ i ∈ Ico 2 j, ((i:ℝ)-1)*n.choose i*((n:ℝ)-1)^(j+1-i)) =
        (∑ i ∈ Ico 2 j, ((i:ℝ)-1)*n.choose i*((n:ℝ)-1)^(j-i))*((n:ℝ)-1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have := (mem_Ico.mp hi).2
      rw [show j+1-i=j-i+1 by omega,pow_succ]; ring
    rw [pow_succ,hh,sum_Ico_succ_top hj,head,show j+1-j=1 by omega,pow_one]
    push_cast
    field_simp
    linear_combination -(n-1 : ℝ)*h

#print axioms fullEq
end
end OAMD.Local
namespace OAMD.Local
noncomputable section
open Finset
variable {V : Type} [DecidableEq V] {U : Finset V} {x : V → ℝ} {a b : V} {E : V → V → Prop}

theorem localSharp {s : ℕ} (hs : 2 ≤ s) (hn : s ≤ U.card) {d : ℝ}
    (hd : d < s*(1-1/(U.card:ℝ))) :
    valid (@Ne V) ∧ isRadius U Ne ((U.card:ℝ)-1) ∧
      (∀ R ∈ cliques U Ne s, maxSize U Ne R = U.card) ∧
      (∑ j ∈ Ico 2 s, ((j:ℝ)-1)*(cliques U Ne j).card*((U.card:ℝ)-1)^(s-j)) +
        (∑ _R ∈ cliques U Ne s, d) < ((U.card:ℝ)-1)^s := by
  refine ⟨⟨fun _ => not_not.mpr rfl,fun _ _ h => Ne.symm h⟩,fullRadius (by omega),?_,?_⟩
  · intro R h
    rw [fullCliques] at h
    exact fullMax (mem_powersetCard.mp h).1
  · simp only [fullCliques,card_powersetCard,sum_const,nsmul_eq_mul]
    rw [fullEq hs hn,mul_comm ((U.card.choose s):ℝ) d]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hd (by exact_mod_cast Nat.choose_pos hn)) _

#print axioms localSharp
end
end OAMD.Local
