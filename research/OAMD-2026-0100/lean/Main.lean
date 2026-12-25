import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Which graphs satisfy a triangle-density bound after a large complete graph is joined on?

For a finite simple graph `G` that is not complete, let `R` be the set of `r` such that the
join of `G` with `r` new universal vertices satisfies the bound. The final statements
(namespace `OAMD.Simple`) are

* `interval`: `R` has no gaps, and the bound is strict strictly between two members;
* `repaired`: the exact condition for `R` to contain all large `r`;
* `infinitely`: the same condition is equivalent to `R` being infinite;
* `neverRepaired`, `bounded`, `upward`: what happens in each case;
* `weightMeaning`: the number `weight` is the count of triples described in the text.

Namespace `OAMD.Examples` has two explicit graphs, one never repaired and one repaired only by
9 to 16 new vertices.

The reduction to counts (namespaces `OAMD.Graph`, `OAMD.Join`, `OAMD.Growth` and the first part
of `OAMD.Simple`) is taken over from the study OAMD-2026-0004. Namespace `OAMD.Turn` is new.
-/

namespace OAMD.Graph
open Finset
variable {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
/-- Any two distinct members of `s` are related. -/
def Clique (s : Finset α) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R x y
/-- `w` is the clique number of the graph on `s`. -/
def MaximalSize (s : Finset α) (w : ℤ) :=
  (∃ c ⊆ s, Clique R c ∧ (c.card : ℤ) = w) ∧
  ∀ c ⊆ s, Clique R c → (c.card : ℤ) ≤ w
/-- No induced four-cycle: the common neighbours of a nonadjacent pair form a clique. -/
def Free (s : Finset α) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ R x y →
    Clique R (s.filter fun z => R x z ∧ R y z)
/-- Every member of `t` outside `s` is adjacent to all other members of `t`. -/
def Universal (s t : Finset α) :=
  ∀ a ∈ t, a ∉ s → ∀ x ∈ t, a ≠ x → R a x

def size (s : Finset α) : ℤ := s.card
def d (x y : α) : ℤ := 1 - (if y = x then 1 else 0)
def third (x y z : α) : ℤ :=
  1 - (if z = x then 1 else 0) - (if z = y then 1 else 0)
def a (x y : α) : ℤ := if R x y then 1 else 0
def c (x y : α) : ℤ := d x y - a R x y
def tri (x y z : α) := a R x y * a R y z * a R z x
/-- Ordered adjacent pairs: twice the number of edges. -/
def edges (s : Finset α) := ∑ x ∈ s, ∑ y ∈ s, a R x y
/-- Ordered nonadjacent pairs of distinct vertices: twice the number of missing edges. -/
def miss (s : Finset α) := ∑ x ∈ s, ∑ y ∈ s, c R x y
def triples (s : Finset α) (f : α → α → α → ℤ) :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z
/-- Ordered triangles: six times the number of triangles. -/
def triangles (s : Finset α) := triples s (tri R)
def p (x y z : α) := c R x y * third x y z
def distinct3 (x y z : α) := d x y * third x y z
def r (x y z : α) := tri R x y z - distinct3 x y z +
  p R x y z + p R y z x + p R z x y
/-- Six times the number of triples with two missing edges plus twelve times the number
with three. -/
def excess (s : Finset α) := triples s (r R)

variable {R} {s t : Finset α} {w : ℤ}
theorem sumd (x : α) (hx : x ∈ s) : ∑ y ∈ s, d x y = size s - 1 := by
  simp [d, size, sum_sub_distrib, hx]
theorem sumthird (x y : α) (hx : x ∈ s) (hy : y ∈ s) :
    ∑ z ∈ s, third x y z = size s - 2 := by
  simp [third, size, sum_sub_distrib, hx, hy]
  ring

omit [DecidableEq α] in
theorem rotate (s : Finset α) (f : α → α → α → ℤ) :
    triples s (fun x y z => f y z x) = triples s f := by
  unfold triples
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]

theorem total (s : Finset α) (f : α → α → ℤ) :
    triples s (fun x y z => f x y * third x y z) =
    (∑ x ∈ s, ∑ y ∈ s, f x y) * (size s - 2) := by
  unfold triples
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum, sumthird x y hx hy]

theorem alld (s : Finset α) :
    (∑ x ∈ s, ∑ y ∈ s, d x y) = size s * (size s - 1) := by
  calc
    _ = ∑ _x ∈ s, (size s - 1) := sum_congr rfl (sumd (s := s))
    _ = _ := by simp [size, mul_sub]

theorem complement (R : α → α → Prop) [DecidableRel R] (s : Finset α) :
    miss R s = size s * (size s - 1) - edges R s := by
  simp only [miss, c, sum_sub_distrib, alld, edges]

theorem expansion (R : α → α → Prop) [DecidableRel R] (s : Finset α) :
    excess R s = triangles R s - size s*(size s-1)*(size s-2) +
      3*miss R s*(size s-2) := by
  have h₁ := rotate s (p R)
  have h₂ := rotate s (fun x y z => p R y z x)
  have h₃ : triples s (p R) = miss R s * (size s - 2) := total s (c R)
  have h₄ : triples s distinct3 = size s*(size s-1)*(size s-2) := by
    unfold distinct3
    rw [total, alld]
  unfold excess triangles
  unfold triples at *
  simp only [r, sum_add_distrib, sum_sub_distrib]
  linarith only [h₁, h₂, h₃, h₄]

theorem evenMiss (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (s : Finset α) : ∃ m : ℤ, 0 ≤ m ∧ miss R s = 2*m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [miss]⟩
  | @insert x s hx ih =>
    obtain ⟨m, hm, e⟩ := ih
    have e' : (∑ y ∈ s, c R y x) = ∑ y ∈ s, c R x y := by
      apply sum_congr rfl
      intro y _
      simp only [c, d, a, eq_comm (a := x), show R y x ↔ R x y from ⟨sym y x, sym x y⟩]
    refine ⟨m + ∑ y ∈ s, c R x y, add_nonneg hm (sum_nonneg ?_), ?_⟩
    · intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      simp [c, d, ne, a]
      split <;> omega
    · have diag : c R x x = 0 := by simp [c, d, a, loop]
      unfold miss at *
      simp only [sum_insert hx, diag, sum_add_distrib, e, e']
      ring

omit [DecidableRel R] in
theorem addClique {u : Finset α} {x : α} (sym : ∀ x y, R x y → R y x)
    (cl : Clique R u) (all : ∀ y ∈ u, x ≠ y → R x y) :
    Clique R (insert x u) := by
  intro y hy z hz ne
  rcases mem_insert.mp hy with rfl|hy1 <;> rcases mem_insert.mp hz with rfl|hz1
  · exact False.elim (ne rfl)
  · exact all _ hz1 ne
  · exact sym _ _ (all _ hy1 ne.symm)
  · exact cl _ hy1 _ hz1 ne

def Upper (R : α → α → Prop) (s : Finset α) (w : ℤ) :=
  ∀ u ⊆ s, Clique R u → (u.card : ℤ) ≤ w
def deg (R : α → α → Prop) [DecidableRel R] (s : Finset α) (x : α) :=
  ∑ z ∈ s, c R x z

theorem universalZero (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    {u : α} (hu : u ∉ s) (adj : ∀ x ∈ s, R u x)
    {x y : α} (hx : x ∈ insert u s) (hy : y ∈ insert u s) :
    r R u x y = 0 ∧ r R y u x = 0 ∧ r R x y u = 0 := by
  rcases mem_insert.mp hx with ex|mx <;> rcases mem_insert.mp hy with ey|my
  · subst x y; simp [r, distinct3, c, d, third, tri, a, p, loop]
  · subst x
    have ne : y ≠ u := fun e => hu (e ▸ my)
    simp [r, distinct3, c, d, third, tri, a, p, loop, ne, ne.symm,
      adj y my, sym _ _ (adj y my)]
  · subst y
    have ne : x ≠ u := fun e => hu (e ▸ mx)
    simp [r, distinct3, c, d, third, tri, a, p, loop, ne, ne.symm,
      adj x mx, sym _ _ (adj x mx)]
  · have nx : x ≠ u := fun e => hu (e ▸ mx)
    have ny : y ≠ u := fun e => hu (e ▸ my)
    by_cases eq : x = y
    · subst y
      simp [r, distinct3, c, d, third, tri, a, p, loop, nx, nx.symm,
        adj x mx, sym _ _ (adj x mx)]
    simp [r, distinct3, c, d, third, tri, a, p, nx, nx.symm, ny, ny.symm, eq,
      Ne.symm eq, adj x mx, sym _ _ (adj y my)]

theorem invariant (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    {u : α} (hu : u ∉ s) (adj : ∀ x ∈ s, R u x) :
    miss R (insert u s) = miss R s ∧ excess R (insert u s) = excess R s := by
  have zero := @universalZero α _ R _ s loop sym u hu adj
  constructor
  · have d₀ : c R u u = 0 := by simp [c, d, a, loop]
    have e : ∑ y ∈ s, c R u y = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have ne : y ≠ u := fun e => hu (e ▸ hy)
      simp [c, d, a, ne, adj y hy]
    unfold miss
    rw [sum_insert hu, sum_insert hu, d₀, e, zero_add, zero_add]
    refine sum_congr rfl fun x hx => ?_
    have ne : x ≠ u := fun e => hu (e ▸ hx)
    rw [sum_insert hu]
    simp [c, d, a, ne.symm, sym _ _ (adj x hx)]
  · unfold excess triples
    rw [sum_insert hu]
    have z₁ : (∑ y ∈ insert u s, ∑ z ∈ insert u s, r R u y z) = 0 :=
      sum_eq_zero fun y hy => sum_eq_zero fun z hz => (zero hy hz).1
    rw [z₁, zero_add]
    refine sum_congr rfl fun x hx => ?_
    have H : x ∈ insert u s := mem_insert_of_mem hx
    rw [sum_insert hu]
    have z₂ : (∑ z ∈ insert u s, r R x u z) = 0 :=
      sum_eq_zero fun z hz => (zero hz H).2.1
    rw [z₂, zero_add]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_insert hu, (zero H (mem_insert_of_mem hy)).2.2, zero_add]

omit [DecidableRel R] in
theorem maxInsert (sym : ∀ x y, R x y → R y x)
    (wc : MaximalSize R s w) {u : α} (hu : u ∉ s) (adj : ∀ x ∈ s, R u x) :
    MaximalSize R (insert u s) (w + 1) := by
  obtain ⟨⟨v, vs, cl, k⟩, top⟩ := wc
  constructor
  · refine ⟨insert u v, insert_subset_insert u vs, addClique sym cl
      (fun x hx _ => adj x (vs hx)), ?_⟩
    rw [card_insert_of_notMem (fun h => hu (vs h))]
    omega
  · intro v sub cl
    have sub' : v.erase u ⊆ s := by
      intro x hx
      exact (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have cl' : Clique R (v.erase u) :=
      fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    have bound := top _ sub' cl'
    have le := card_le_card (show v ⊆ insert u (v.erase u) by
      intro x hx
      by_cases h : x = u
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,hx⟩)))
    rw [card_insert_of_notMem (notMem_erase _ _)] at le
    omega

end OAMD.Graph

namespace OAMD.Join
/-- A positive common denominator. -/
def D (n h : ℤ) := n*(2*n^2-h^2)
/-- `E / D` is six times the threshold `B`. -/
def E (n h m : ℤ) := (n-2)*(4*m*D n h-h^2*(2*n-h)*(n*(n-1)-2*m))

theorem positiveD {n h : ℤ} (hh : 1 ≤ h) (hn : h < n) : 0 < D n h := by
  have p : 0 < n := by omega
  have k : 0 < 2*n^2-h^2 := by nlinarith
  exact mul_pos p k

end OAMD.Join

namespace OAMD.Growth

def f (x : ℚ) := (2-x)/(2-x^2)
/-- The threshold: the bound says that the weighted triple count is at most `B`. -/
def B (n h m : ℚ) := (n-2)/3 *
  (2*m-h^2*(2*n-h)/(n*(2*n^2-h^2))*(n*(n-1)/2-m))
/-- The right-hand side of the formula for `12 B`, with `g = 4 m - h²`. -/
def piece (n h g : ℚ) :=
  (1-2/n)*(g*(2*n+h*(h/n)*f (h/n))+h^2*(h+2*f (h/n)))

/-- The formula for `12 B`. -/
theorem splitB {n h : ℚ} (hh : 0 < h) (hn : h < n) (m : ℚ) :
    12*B n h m = piece n h (4*m-h^2) := by
  have np := hh.trans hn
  have d : 0 < 2*n^2-h^2 := by nlinarith
  have q : 0 < 2-(h/n)^2 := by
    have z : h/n < 1 := (div_lt_iff₀ np).mpr (by linarith)
    nlinarith [div_pos hh np]
  have fval : f (h/n) = (2*n-h)*n/(2*n^2-h^2) := by
    unfold f
    rw [div_eq_div_iff q.ne' d.ne']
    field_simp
  unfold B piece
  rw [fval]
  generalize he : 2*n^2-h^2 = v at d ⊢
  field_simp
  rw [← he]
  ring

theorem rangeF {x : ℚ} (lo : 0 < x) (hi : x < 1) :
    0 < f x ∧ f x ≤ 1 := by
  have d : 0 < 2-x^2 := by nlinarith
  exact ⟨div_pos (by linarith) d, (div_le_iff₀ d).mpr (by nlinarith)⟩

end OAMD.Growth

namespace OAMD.Join
open OAMD.Growth

theorem ratio {n h : ℤ} (hh : 1 ≤ h) (hn : h < n) (m : ℤ) :
    (E n h m : ℚ) / (D n h : ℚ) = 6*B n h m := by
  have np : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have dp : 0 < 2*(n:ℚ)^2-(h:ℚ)^2 := by
    exact_mod_cast (show 0 < 2*n^2-h^2 by nlinarith)
  unfold E D B
  push_cast
  generalize he : 2*(n:ℚ)^2-(h:ℚ)^2 = v at dp ⊢
  field_simp
  ring

end OAMD.Join

namespace OAMD.Graph
open Finset OAMD.Join
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} [DecidableRel R]
variable {s t : Finset α} {w : ℤ}

/-- The bound with denominators cleared: it holds exactly when `gap` is nonnegative. -/
def gap (R : α → α → Prop) [DecidableRel R] (s : Finset α) (w : ℤ) : ℤ :=
  (size s-2)*w*(3*(size s)^2-w^2)*edges R s - D (size s) (size s-w)*triangles R s

theorem normalize {m : ℤ} (e : miss R s = 2*m) (w : ℤ) :
    gap R s w = E (size s) (size s-w) m - D (size s) (size s-w)*excess R s := by
  have edge : edges R s = size s * (size s - 1) - 2*m := by
    linarith only [complement R s, e]
  unfold gap
  rw [expansion, e, edge]
  unfold E D
  ring

omit [DecidableRel R] [DecidableEq α] in
theorem rangeW (n3 : 3 ≤ size s) (wc : MaximalSize R s w) : 1 ≤ w ∧ w ≤ size s := by
  unfold size at *
  obtain ⟨v, vs, _, e⟩ := wc.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  have single : Clique R {x} := by
    intro y hy z hz ne
    exact False.elim (ne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm))
  have lb := wc.2 _ (singleton_subset_iff.mpr hx) single
  rw [card_singleton] at lb
  have ub := card_le_card vs
  omega

/-- Right side minus left side of the bound, in rational densities. -/
def slack (R : α → α → Prop) [DecidableRel R] (s : Finset α) (w : ℤ) : ℚ :=
  let n : ℚ := size s
  let k := (w : ℚ)/n
  let e := (edges R s : ℚ)/(n*(n-1))
  let t := (triangles R s : ℚ)/(n*(n-1)*(n-2))
  (3-k^2)*k*e-(1+2*k-k^2)*t

omit [DecidableEq α] in
theorem densityForm (R : α → α → Prop) [DecidableRel R] (s : Finset α)
    (w : ℤ) (n3 : 3 ≤ size s) :
    (0 ≤ slack R s w ↔ 0 ≤ gap R s w) ∧ (0 < slack R s w ↔ 0 < gap R s w) := by
  have n : (3:ℚ) ≤ size s := by exact_mod_cast n3
  have a : (0:ℚ) < size s := by linarith
  have b : (0:ℚ) < size s - 1 := by linarith
  have c : (0:ℚ) < size s - 2 := by linarith
  let z := (size s : ℚ)^4 * (size s-1)*(size s-2)
  have p : 0 < z := by unfold z; positivity
  have eq : slack R s w = (gap R s w : ℚ)/z := by
    unfold slack gap D z
    dsimp only
    push_cast
    field_simp
    ring
  rw [eq, le_div_iff₀ p, lt_div_iff₀ p, zero_mul]
  constructor <;> exact_mod_cast Iff.rfl

end OAMD.Graph

/-! ## Arbitrary graphs: several new vertices at once -/

namespace OAMD.Graph
open Finset OAMD.Join OAMD.Growth
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} [DecidableRel R]
variable {s t : Finset α} {w : ℤ}

/-- Adding any finite set of universal vertices leaves the two counts unchanged and raises
the clique number by the number of new vertices. No four-cycle hypothesis is needed. -/
theorem invariantAll (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (wc : MaximalSize R s w) (sub : s ⊆ t) (univ : Universal R s t) :
    miss R t = miss R s ∧ excess R t = excess R s ∧
    MaximalSize R t (w + (size t - size s)) := by
  suffices all : ∀ v : Finset α, v ⊆ t \ s →
      miss R (s ∪ v) = miss R s ∧ excess R (s ∪ v) = excess R s ∧
      MaximalSize R (s ∪ v) (w + (size (s ∪ v) - size s)) by
    have final := all _ (Subset.refl (t \ s))
    rwa [union_sdiff_of_subset sub] at final
  intro v
  induction v using Finset.induction_on with
  | empty => simp [wc]
  | @insert u v hu ih =>
    intro inc
    obtain ⟨inT,outS⟩ := mem_sdiff.mp (inc (mem_insert_self _ _))
    have inc' : v ⊆ t \ s := fun _ h => inc (mem_insert_of_mem h)
    obtain ⟨mv, ev, cv⟩ := ih inc'
    have out : u ∉ s ∪ v := fun h => (mem_union.mp h).elim outS hu
    have adj : ∀ x ∈ s ∪ v, R u x := by
      intro x hx
      have xt := (mem_union.mp hx).elim (fun h => sub h) (fun h => (mem_sdiff.mp (inc' h)).1)
      exact univ u inT outS x xt (fun e => out (e.symm ▸ hx))
    obtain ⟨m', e'⟩ := invariant loop sym out adj
    have nz : size (insert u (s ∪ v)) = size (s ∪ v) + 1 := by
      simp [size, card_insert_of_notMem out]
    rw [union_insert, nz, show w + (size (s ∪ v) + 1 - size s) =
      w + (size (s ∪ v) - size s) + 1 by ring]
    exact ⟨m'.trans mv, e'.trans ev, maxInsert sym cv out adj⟩

/-- The weighted count of triples is never negative. -/
theorem excessNonneg (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (s : Finset α) : 0 ≤ excess R s := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
  have xy : R y x ↔ R x y := ⟨sym _ _, sym _ _⟩
  have yz : R z y ↔ R y z := ⟨sym _ _, sym _ _⟩
  have zx : R x z ↔ R z x := ⟨sym _ _, sym _ _⟩
  by_cases e₁ : x = y
  · subst e₁
    by_cases e₂ : x = z
    · subst e₂; simp [r, tri, distinct3, p, c, d, third, a, loop]
    · simp [r, tri, distinct3, p, c, d, third, a, loop, e₂, Ne.symm e₂]
  by_cases e₂ : y = z
  · subst e₂; simp [r, tri, distinct3, p, c, d, third, a, loop, e₁, Ne.symm e₁]
  by_cases e₃ : x = z
  · subst e₃; simp [r, tri, distinct3, p, c, d, third, a, loop, e₁, Ne.symm e₁]
  by_cases A : R x y <;> by_cases B : R y z <;> by_cases C : R z x <;>
    simp [r, tri, distinct3, p, c, d, third, a, e₁, e₂, e₃, Ne.symm e₁, Ne.symm e₂, Ne.symm e₃,
      A, B, C]

/-- The bound after an extension, written with counts of the original graph only. -/
theorem gapAfter (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (wc : MaximalSize R s w) (sub : s ⊆ t) (univ : Universal R s t) {m : ℤ}
    (e : miss R s = 2*m) :
    gap R t (w + (size t - size s)) =
      E (size t) (size s - w) m - D (size t) (size s - w) * excess R s := by
  obtain ⟨mt, et, -⟩ := invariantAll loop sym wc sub univ
  rw [normalize (mt.trans e), et]
  congr 2 <;> ring_nf

end OAMD.Graph

namespace OAMD.Join
open OAMD.Growth

/-- If `4m < h²` the threshold is eventually negative. -/
theorem eventuallyNegative {n h m : ℤ} (hh : 1 ≤ h) (hn : h < n) (n3 : 3 ≤ n)
    (g : 4*m < h^2) (large : h^2*(h+2) < 2*n) : E n h m < 0 := by
  have p : (0 : ℚ) < D n h := by exact_mod_cast positiveD hh hn
  have h0 : (0:ℚ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn' : (h:ℚ) < n := by exact_mod_cast hn
  have np : (0:ℚ) < n := h0.trans hn'
  have three : (3:ℚ) ≤ n := by exact_mod_cast n3
  have F := rangeF (div_pos h0 np) ((div_lt_iff₀ np).mpr (by linarith : (h:ℚ) < 1*n))
  have g' : 4*(m:ℚ)-h^2 ≤ -1 := by exact_mod_cast (show 4*m-h^2 ≤ -1 by omega)
  have big : (h:ℚ)^2*(h+2) < 2*n := by exact_mod_cast large
  have P : (0:ℚ) < 1-2/n := sub_pos.mpr ((div_lt_iff₀ np).mpr (by linarith))
  have neg : piece n h (4*m-h^2) < 0 := by
    unfold piece
    refine mul_neg_of_pos_of_neg P ?_
    have k : 0 ≤ (h:ℚ)*(h/n)*f (h/n) :=
      mul_nonneg (mul_nonneg h0.le (div_pos h0 np).le) F.1.le
    have u : (4*(m:ℚ)-h^2)*(2*n+h*(h/n)*f (h/n)) ≤ -1*(2*n+h*(h/n)*f (h/n)) :=
      mul_le_mul_of_nonneg_right g' (by linarith)
    have v : (h:ℚ)^2*(h+2*f (h/n)) ≤ h^2*(h+2) :=
      mul_le_mul_of_nonneg_left (by linarith [F.2]) (by positivity)
    linarith
  have s := splitB h0 hn' (m:ℚ)
  have q : (E n h m : ℚ) / D n h < 0 := by rw [ratio hh hn]; linarith
  have z : (E n h m : ℚ) < 0 := by
    by_contra c
    exact absurd q (not_lt.mpr (div_nonneg (not_lt.mp c) p.le))
  exact_mod_cast z

end OAMD.Join

namespace OAMD.Turn
open OAMD.Join

/-- `F ≥ 0` is the bound with denominators cleared, for `n` vertices; `x` is `6 b`. -/
def F (n h m x : ℤ) : ℤ := E n h m - D n h * x

/-- The coefficient of `m` in the change of the threshold from `n` to `n + 1`. -/
def slope (n h : ℤ) : ℤ :=
  4*(h^5 + 2*h^3*n^3 - 3*h^3*n^2 - 5*h^3*n - 2*h^3 - 6*h^2*n^4 - 4*h^2*n^3 + 4*h^2*n^2 +
    2*h^2*n + 4*n^6 + 12*n^5 + 12*n^4 + 4*n^3)

/-- The part of the change of the threshold that does not contain `m`. -/
def drop (n h : ℤ) : ℤ :=
  2*h^2*n*(n-1)*(n+1)*(h^3 - 3*h^2*n - 3*h*n - 2*h + 2*n^3 + 6*n^2 + 4*n)

theorem cross (n h m x : ℤ) :
    F (n+1) h m x * D n h - F n h m x * D (n+1) h = slope n h * m - drop n h := by
  unfold F E D slope drop; ring

theorem split {n h : ℤ} (hn : h < n) : ∃ s : ℤ, 0 ≤ s ∧ n = h + s :=
  ⟨n - h, by omega, by ring⟩

theorem slopePos {n h : ℤ} (hh : 1 ≤ h) (hn : h < n) : 0 < slope n h := by
  obtain ⟨s, hs, rfl⟩ := split hn
  have h0 : 0 < h := by omega
  have e : slope (h+s) h = 4*(6*h^5*s + 6*h^5 + 30*h^4*s^2 + 42*h^4*s + 11*h^4 + 58*h^3*s^3 +
      105*h^3*s^2 + 51*h^3*s + 4*h^3 + 54*h^2*s^4 + 116*h^2*s^3 + 76*h^2*s^2 + 14*h^2*s +
      24*h*s^5 + 60*h*s^4 + 48*h*s^3 + 12*h*s^2 + 4*s^6 + 12*s^5 + 12*s^4 + 4*s^3) := by
    unfold slope; ring
  rw [e]; positivity

/-- The number of missing edges at which the threshold turns grows with `n`. -/
theorem turning {n h : ℤ} (hh : 1 ≤ h) (hn : h < n) :
    0 < drop (n+1) h * slope n h - drop n h * slope (n+1) h := by
  have d : 0 < 2*(n+1)^2 - h^2 := by nlinarith
  obtain ⟨s, hs, rfl⟩ := split hn
  have h0 : 0 < h := by omega
  have e : drop (h+s+1) h * slope (h+s) h - drop (h+s) h * slope (h+s+1) h =
      8*h^2*(h+s)*(h+s+1)*(2*(h+s+1)^2 - h^2)*(3*h^5 + 27*h^4*s^2 + 93*h^4*s + 60*h^4 +
      66*h^3*s^3 + 300*h^3*s^2 + 378*h^3*s + 124*h^3 + 48*h^2*s^4 + 316*h^2*s^3 + 660*h^2*s^2 +
      496*h^2*s + 96*h^2 + 12*h*s^5 + 128*h*s^4 + 420*h*s^3 + 560*h*s^2 + 288*h*s + 32*h +
      16*s^5 + 96*s^4 + 208*s^3 + 192*s^2 + 64*s) := by
    unfold slope drop; ring
  rw [e]
  exact mul_pos (mul_pos (by positivity) d) (by positivity)

/-- At `4 m = h²` the threshold still rises. -/
theorem level {n h : ℤ} (hh : 1 ≤ h) (hn : h < n) : 4 * drop n h < slope n h * h^2 := by
  obtain ⟨s, hs, rfl⟩ := split hn
  have h0 : 0 < h := by omega
  have e : slope (h+s) h * h^2 - 4 * drop (h+s) h =
      4*h^2*(24*h^4*s + 28*h^4 + 84*h^3*s^2 + 148*h^3*s + 40*h^3 + 80*h^2*s^3 + 232*h^2*s^2 +
      152*h^2*s + 16*h^2 + 24*h*s^4 + 144*h*s^3 + 168*h*s^2 + 48*h*s + 32*s^4 + 64*s^3 +
      32*s^2)/4 := by
    rw [mul_assoc 4, Int.mul_ediv_cancel_left _ (by norm_num)]
    unfold slope drop; ring
  have p : 0 < 4*h^2*(24*h^4*s + 28*h^4 + 84*h^3*s^2 + 148*h^3*s + 40*h^3 + 80*h^2*s^3 +
      232*h^2*s^2 + 152*h^2*s + 16*h^2 + 24*h*s^4 + 144*h*s^3 + 168*h*s^2 + 48*h*s + 32*s^4 +
      64*s^3 + 32*s^2)/4 := by
    rw [mul_assoc 4, Int.mul_ediv_cancel_left _ (by norm_num)]
    positivity
  omega

/-- If the threshold does not rise from `n` to `n + 1`, it falls from `n + 1` to `n + 2`. -/
theorem fall {n h m : ℤ} (hh : 1 ≤ h) (hn : h < n) (flat : slope n h * m - drop n h ≤ 0) :
    slope (n+1) h * m - drop (n+1) h < 0 := by
  have a := slopePos hh hn
  have b := slopePos hh (show h < n+1 by omega)
  have t := turning hh hn
  have k : slope n h * (slope (n+1) h * m - drop (n+1) h) < 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos b.le flat]
  exact (pos_iff_neg_of_mul_neg k).mp a

theorem riseStep {n h m x : ℤ} (hh : 1 ≤ h) (hn : h < n) (g : h^2 ≤ 4*m)
    (up : 0 ≤ F n h m x) : 0 < F (n+1) h m x := by
  have a := slopePos hh hn
  have l := level hh hn
  have p := positiveD hh hn
  have q := positiveD hh (show h < n+1 by omega)
  have c := cross n h m x
  have r : 0 < slope n h * m - drop n h := by
    linarith [mul_le_mul_of_nonneg_left g a.le]
  have s : 0 < F (n+1) h m x * D n h := by linarith [mul_nonneg up q.le]
  exact pos_of_mul_pos_left s p.le

/-- A sequence that falls ever after it once fails to rise has no valley. -/
theorem noValley (u : ℕ → ℚ) (step : ∀ k, u (k+1) ≤ u k → u (k+2) < u (k+1)) {i j k : ℕ}
    (ij : i < j) (jk : j < k) {b : ℚ} (hi : b ≤ u i) (hk : b ≤ u k) : b < u j := by
  by_contra low
  have low : u j ≤ b := not_lt.mp low
  have turn : ∃ q, i ≤ q ∧ q < j ∧ u (q+1) ≤ u q := by
    by_contra no
    push Not at no
    have rise : ∀ d, i + d + 1 ≤ j → u i < u (i+d+1) := by
      intro d
      induction d with
      | zero => intro le; exact no i le_rfl (by omega)
      | succ d ih => intro le; exact (ih (by omega)).trans (no (i+d+1) (by omega) (by omega))
    have := rise (j-i-1) (by omega)
    rw [show i+(j-i-1)+1 = j by omega] at this
    linarith
  obtain ⟨q, -, qj, flat⟩ := turn
  have down : ∀ d, u (q+d+2) < u (q+d+1) := by
    intro d
    induction d with
    | zero => exact step q flat
    | succ d ih => exact step (q+d+1) ih.le
  have far : ∀ d, u (j+d+1) < u j := by
    intro d
    induction d with
    | zero =>
      have := down (j-q-1)
      rwa [show q+(j-q-1)+2 = j+0+1 by omega, show q+(j-q-1)+1 = j by omega] at this
    | succ d ih =>
      have := down (j+d-q)
      rw [show q+(j+d-q)+2 = j+(d+1)+1 by omega, show q+(j+d-q)+1 = j+d+1 by omega] at this
      exact this.trans ih
  have := far (k-j-1)
  rw [show j+(k-j-1)+1 = k by omega] at this
  linarith

/-- The arithmetic interval statement. -/
theorem between {n h m x : ℤ} (hh : 1 ≤ h) (hn : h < n) {i j k : ℕ} (ij : i < j) (jk : j < k)
    (hi : 0 ≤ F (n+i) h m x) (hk : 0 ≤ F (n+k) h m x) : 0 < F (n+j) h m x := by
  let u : ℕ → ℚ := fun r => (F (n+r) h m x : ℚ) / (D (n+r) h : ℚ)
  have pos : ∀ r : ℕ, (0:ℚ) < D (n+r) h := fun r => by
    exact_mod_cast positiveD hh (show h < n+r by omega)
  have diff : ∀ r : ℕ, u (r+1) ≤ u r ↔ slope (n+r) h * m - drop (n+r) h ≤ 0 := by
    intro r
    have c := cross (n+r) h m x
    have e : n + ((r+1 : ℕ) : ℤ) = n + r + 1 := by push_cast; ring
    have p1 := pos (r+1)
    simp only [u]
    rw [div_le_div_iff₀ p1 (pos r), e, ← c, sub_nonpos]
    exact_mod_cast Iff.rfl
  have diff' : ∀ r : ℕ, u (r+1) < u r ↔ slope (n+r) h * m - drop (n+r) h < 0 := by
    intro r
    have c := cross (n+r) h m x
    have e : n + ((r+1 : ℕ) : ℤ) = n + r + 1 := by push_cast; ring
    have p1 := pos (r+1)
    simp only [u]
    rw [div_lt_div_iff₀ p1 (pos r), e, ← c, sub_neg]
    exact_mod_cast Iff.rfl
  have step : ∀ r, u (r+1) ≤ u r → u (r+2) < u (r+1) := by
    intro r flat
    have f := fall hh (show h < n+r by omega) ((diff r).mp flat)
    refine (diff' (r+1)).mpr ?_
    push_cast
    rw [← add_assoc]
    exact f
  have res := noValley u step ij jk (b := 0) (div_nonneg (by exact_mod_cast hi) (pos i).le)
    (div_nonneg (by exact_mod_cast hk) (pos k).le)
  have := (lt_div_iff₀ (pos j)).mp res
  rw [zero_mul] at this
  exact_mod_cast this

/-- Twice the cleared bound as a polynomial in `t = n - h`, the clique number after joining. -/
theorem quartic (h t m x : ℤ) : 2 * F (h+t) h m x =
    -(h^3*(2*x - 3*(4*m-h^2)*h + 6*(4*m-h^2) - h^3 + 4*h)) +
    -(h^2*(10*x - 15*(4*m-h^2)*h + 24*(4*m-h^2) - 5*h^3 + 12*h))*t +
    -(2*h*(6*x - 12*(4*m-h^2)*h + 12*(4*m-h^2) - 3*h^3 - 3*h^2 + 4*h))*t^2 +
    2*(-2*x + 8*(4*m-h^2)*h - 4*(4*m-h^2) + h^3 + 2*h^2)*t^3 + 4*(4*m-h^2)*t^4 := by
  unfold F E D; ring

/-- The boundary case `4 m = h²` with a large count of triples: the bound always fails. -/
theorem never {n h m x : ℤ} (hh : 1 ≤ h) (hn : h < n) (g : 4*m = h^2)
    (big : h^2*(h+2) ≤ 2*x) : F n h m x < 0 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℤ, 0 < t ∧ n = h + t := ⟨n - h, by omega, by ring⟩
  have q := quartic h t m x
  rw [g] at q
  have h0 : 0 < h := by omega
  have a : 0 < h^3*(2*x - h^3 + 4*h) := mul_pos (by positivity) (by nlinarith)
  have b : 0 ≤ h^2*(10*x - 5*h^3 + 12*h)*t :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) ht.le
  have c : 0 ≤ 2*h*(6*x - 3*h^3 - 3*h^2 + 4*h)*t^2 :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
  have d : 0 ≤ 2*(2*x - h^3 - 2*h^2)*t^3 :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- A polynomial with positive leading coefficient is positive far out. -/
theorem lead (a b c d : ℤ) : ∃ N : ℤ, ∀ t ≥ N, ∀ e ≥ (1:ℤ), 0 < a + b*t + c*t^2 + d*t^3 + e*t^4 := by
  refine ⟨|a|+|b|+|c|+|d|+1, fun t ht e he => ?_⟩
  have := neg_abs_le a; have := neg_abs_le b; have := neg_abs_le c; have := neg_abs_le d
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; have := abs_nonneg d
  have t1 : 1 ≤ t := by linarith
  have t2 : 1 ≤ t^2 := one_le_pow₀ t1
  have t3 : t^2 ≤ t^3 := pow_le_pow_right₀ t1 (by norm_num)
  have t4 : t ≤ t^3 := le_self_pow₀ t1 (by norm_num)
  have t0 : 0 ≤ t^3 := by positivity
  have A : -(|a| * t^3) ≤ a := by nlinarith
  have B : -(|b| * t^3) ≤ b*t := by nlinarith
  have C : -(|c| * t^3) ≤ c*t^2 := by nlinarith
  have G : -(|d| * t^3) ≤ d*t^3 := by nlinarith
  have H : (|a|+|b|+|c|+|d|+1)*t^3 ≤ e*t^4 := by
    have : t^4 ≤ e*t^4 := le_mul_of_one_le_left (by positivity) he
    have : (|a|+|b|+|c|+|d|+1)*t^3 ≤ t*t^3 := mul_le_mul_of_nonneg_right ht t0
    linarith [show t*t^3 = t^4 by ring]
  linarith

/-- The repaired cases: the bound holds strictly for all large `n`. -/
theorem always {h m x : ℤ} (cases : h^2 < 4*m ∨ 4*m = h^2 ∧ 2*x < h^2*(h+2)) :
    ∃ N : ℤ, ∀ n ≥ N, 0 < F n h m x := by
  rcases cases with g | ⟨g, small⟩
  · obtain ⟨N, hN⟩ := lead
      (-(h^3*(2*x - 3*(4*m-h^2)*h + 6*(4*m-h^2) - h^3 + 4*h)))
      (-(h^2*(10*x - 15*(4*m-h^2)*h + 24*(4*m-h^2) - 5*h^3 + 12*h)))
      (-(2*h*(6*x - 12*(4*m-h^2)*h + 12*(4*m-h^2) - 3*h^3 - 3*h^2 + 4*h)))
      (2*(-2*x + 8*(4*m-h^2)*h - 4*(4*m-h^2) + h^3 + 2*h^2))
    refine ⟨h + N, fun n hn => ?_⟩
    have q := quartic h (n-h) m x
    rw [show h + (n-h) = n by ring] at q
    have := hN (n-h) (by linarith) (4*(4*m-h^2)) (by omega)
    linarith
  · obtain ⟨N, hN⟩ := lead 0
      (-(h^3*(2*x - h^3 + 4*h))) (-(h^2*(10*x - 5*h^3 + 12*h)))
      (-(2*h*(6*x - 3*h^3 - 3*h^2 + 4*h)))
    refine ⟨h + max N 1, fun n hn => ?_⟩
    have q := quartic h (n-h) m x
    rw [show h + (n-h) = n by ring, g] at q
    have t1 : 1 ≤ n-h := by linarith [le_max_right N 1]
    have := hN (n-h) (by linarith [le_max_left N 1]) (2*(-2*x + h^3 + 2*h^2)) (by nlinarith)
    have k : 0 < (n-h) * (2 * F n h m x) := by rw [q]; linarith
    have := pos_of_mul_pos_right k (by linarith)
    linarith

end OAMD.Turn

namespace OAMD.Simple
open Finset OAMD.Graph

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

omit [DecidableEq V] in
theorem edgesTwice (G : SimpleGraph V) [DecidableRel G.Adj] :
    edges G.Adj univ = 2 * (#G.edgeFinset : ℤ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  have k : edges G.Adj univ = ((∑ v, G.degree v : ℕ) : ℤ) := by
    unfold edges a
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2
    ext y; simp
  rw [k, h]; push_cast; rfl

theorem sixOrders (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    #{q ∈ ({q : V × V × V | G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ G.Adj q.2.2 q.1} : Finset _) |
      ({q.1, q.2.1, q.2.2} : Finset V) = {x, y, z}} = 6 := by
  have e : ({q ∈ ({q : V × V × V | G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ G.Adj q.2.2 q.1} : Finset _) |
      ({q.1, q.2.1, q.2.2} : Finset V) = {x, y, z}} : Finset _) =
      {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)} := by
    ext ⟨p, q, r⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨pq, qr, rp⟩, eq⟩
      have hp : p ∈ ({x,y,z} : Finset V) := by rw [← eq]; simp
      have hq : q ∈ ({x,y,z} : Finset V) := by rw [← eq]; simp
      have hr : r ∈ ({x,y,z} : Finset V) := by rw [← eq]; simp
      simp only [mem_insert, mem_singleton] at hp hq hr
      have := pq.ne; have := qr.ne; have := rp.ne
      grind
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
        (refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          first | assumption | (apply SimpleGraph.Adj.symm; assumption) | (ext; simp; done) | (ext; simp; tauto))
  rw [e]
  have := xy.ne; have := xz.ne; have := yz.ne
  repeat rw [card_insert_of_notMem (by simp; grind)]
  simp

theorem trianglesSix (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangles G.Adj univ = 6 * (#(G.cliqueFinset 3) : ℤ) := by
  let T : Finset (V × V × V) := {q | G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ G.Adj q.2.2 q.1}
  have t : triangles G.Adj univ = (#T : ℤ) := by
    unfold triangles triples tri a
    simp only [T, ← sum_product', card_filter, Nat.cast_sum, univ_product_univ]
    refine sum_congr rfl fun q _ => ?_
    by_cases A : G.Adj q.1 q.2.1 <;> by_cases B : G.Adj q.2.1 q.2.2 <;>
      by_cases C : G.Adj q.2.2 q.1 <;> simp [A, B, C]
  have maps : ∀ q ∈ T, ({q.1, q.2.1, q.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
    intro q hq
    obtain ⟨A, B, C⟩ := (mem_filter.mp hq).2
    exact SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨A, C.symm, B⟩)
  have c : #T = 6 * #(G.cliqueFinset 3) := by
    rw [card_eq_sum_card_fiberwise maps, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    exact sixOrders G xy xz yz
  rw [t, c]; push_cast; rfl

/-- Edge density: edges divided by the number of pairs of vertices. -/
def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (#G.edgeFinset : ℚ) / (Fintype.card V).choose 2
/-- Triangle density: triangles divided by the number of triples of vertices. -/
def triangleDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (#(G.cliqueFinset 3) : ℚ) / (Fintype.card V).choose 3
omit [DecidableEq V] in
/-- Clique number divided by the number of vertices. -/
noncomputable def cliqueDensity (G : SimpleGraph V) : ℚ :=
  (G.cliqueNum : ℚ) / Fintype.card V
/-- The right-hand side of the triangle bound. -/
noncomputable def ceiling (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (3 - cliqueDensity G ^ 2) * cliqueDensity G * edgeDensity G /
    (1 + 2 * cliqueDensity G - cliqueDensity G ^ 2)

omit [DecidableEq V] in
theorem maxOf (G : SimpleGraph V) : MaximalSize G.Adj univ (G.cliqueNum : ℤ) := by
  constructor
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact ⟨s, subset_univ _, fun x hx y hy ne => hs.isClique hx hy ne, by rw [hs.card_eq]⟩
  · intro c _ cl
    exact_mod_cast SimpleGraph.IsClique.card_le_cliqueNum (G := G) (t := c)
      (fun x hx y hy ne => cl x hx y hy ne)

theorem slackOf (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    (0 ≤ slack G.Adj univ (G.cliqueNum : ℤ) ↔ triangleDensity G ≤ ceiling G) ∧
    (0 < slack G.Adj univ (G.cliqueNum : ℤ) ↔ triangleDensity G < ceiling G) := by
  have n : (3 : ℚ) ≤ Fintype.card V := by exact_mod_cast three
  have w0 : (0 : ℚ) ≤ G.cliqueNum := Nat.cast_nonneg _
  have w1 : (G.cliqueNum : ℚ) ≤ Fintype.card V := by
    have := G.cliqueNum_le_natCard
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  have k0 : 0 ≤ cliqueDensity G := div_nonneg w0 (by linarith)
  have k1 : cliqueDensity G ≤ 1 := div_le_one_of_le₀ w1 (by linarith)
  have pos : 0 < 1 + 2 * cliqueDensity G - cliqueDensity G ^ 2 := by nlinarith
  have c2 : ((Fintype.card V).choose 2 : ℚ) = Fintype.card V * (Fintype.card V - 1) / 2 :=
    Nat.cast_choose_two ℚ _
  have c3 : ((Fintype.card V).choose 3 : ℚ) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) / 6 := by
    have h := Nat.choose_succ_right_eq (Fintype.card V) 2
    have h' : ((Fintype.card V).choose 3 : ℚ) * 3 =
        (Fintype.card V).choose 2 * (Fintype.card V - 2) := by
      rw [show ((Fintype.card V : ℚ) - 2) = ((Fintype.card V - 2 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega)]; norm_num]
      exact_mod_cast h
    rw [c2] at h'
    linarith
  have eq : slack G.Adj univ (G.cliqueNum : ℤ) =
      (3 - cliqueDensity G ^ 2) * cliqueDensity G * edgeDensity G -
      triangleDensity G * (1 + 2 * cliqueDensity G - cliqueDensity G ^ 2) := by
    have a : (0:ℚ) < Fintype.card V := by linarith
    have b : (0:ℚ) < (Fintype.card V : ℚ) - 1 := by linarith
    have c : (0:ℚ) < (Fintype.card V : ℚ) - 2 := by linarith
    unfold slack edgeDensity triangleDensity cliqueDensity
    rw [edgesTwice, trianglesSix, c2, c3]
    simp only [size, card_univ]
    push_cast
    field_simp
  rw [eq, ceiling, le_div_iff₀ pos, lt_div_iff₀ pos, sub_nonneg, sub_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem imageSlack {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G ↪g H) (w : ℤ) :
    slack H.Adj (univ.map f.toEmbedding) w = slack G.Adj univ w := by
  have k : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := fun x y => f.map_rel_iff
  have e : edges H.Adj (univ.map f.toEmbedding) = edges G.Adj univ := by
    simp only [edges, sum_map, a, RelEmbedding.coe_toEmbedding, k]
  have t : triangles H.Adj (univ.map f.toEmbedding) = triangles G.Adj univ := by
    simp only [triangles, triples, sum_map, tri, a, RelEmbedding.coe_toEmbedding, k]
  simp only [slack, e, t, size, card_map]

omit [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem imageMax {G : SimpleGraph V} {H : SimpleGraph U} (f : G ↪g H) :
    MaximalSize H.Adj (univ.map f.toEmbedding) (G.cliqueNum : ℤ) := by
  classical
  have k : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := fun x y => f.map_rel_iff
  obtain ⟨⟨c, _, cl, e⟩, top⟩ := maxOf G
  constructor
  · refine ⟨c.map f.toEmbedding, map_subset_map.mpr (subset_univ _), ?_, by rw [card_map, e]⟩
    intro _ px _ py ne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp px
    obtain ⟨y, hy, rfl⟩ := mem_map.mp py
    exact (k x y).mpr (cl x hx y hy fun h => ne (h ▸ rfl))
  · intro c sub cl
    obtain ⟨d, -, rfl⟩ := subset_map_iff.mp sub
    rw [card_map]
    refine top d (subset_univ _) fun x hx y hy ne => (k x y).mp ?_
    exact cl _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy) fun h => ne (f.injective h)

theorem missDouble (G : SimpleGraph V) [DecidableRel G.Adj] :
    miss G.Adj univ = 2 * (#Gᶜ.edgeFinset : ℤ) := by
  rw [← edgesTwice]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · subst e; simp [c, d, a]
  · by_cases A : G.Adj x y <;> simp [c, d, a, e, Ne.symm e, A]

/-- The join of `G` with a complete graph on `W`: the vertices of `W` are adjacent to
everything. -/
def join (G : SimpleGraph V) (W : Type*) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr a, .inr b => a ≠ b
    | _, _ => True
  symm := ⟨by rintro (u|u) (v|v) h <;> first | exact h.symm | trivial⟩
  loopless := ⟨by rintro (u|u) h; exacts [G.loopless.irrefl _ h, h rfl]⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (W : Type*) [DecidableEq W] :
    DecidableRel (join G W).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial

/-- `G` sits inside its join as an induced subgraph. -/
def inJoin (G : SimpleGraph V) (W : Type*) : G ↪g join G W where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem joinUniversal (G : SimpleGraph V) (W : Type*) :
    ∀ a, a ∉ Set.range (inJoin G W) → ∀ x, a ≠ x → (join G W).Adj a x := by
  rintro (a|a) out (x|x) ne
  · exact (out ⟨a, rfl⟩).elim
  · trivial
  · trivial
  · exact fun e => ne (e ▸ rfl)

/-- The bound for the join, expressed with counts of `G` only. -/
theorem joinForm (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) (r : ℕ) :
    (triangleDensity (join G (Fin r)) ≤ ceiling (join G (Fin r)) ↔
    0 ≤ OAMD.Join.E ((Fintype.card V : ℤ) + r) (Fintype.card V - G.cliqueNum) #Gᶜ.edgeFinset -
      OAMD.Join.D ((Fintype.card V : ℤ) + r) (Fintype.card V - G.cliqueNum) *
        excess G.Adj univ) ∧
    (triangleDensity (join G (Fin r)) < ceiling (join G (Fin r)) ↔
    0 < OAMD.Join.E ((Fintype.card V : ℤ) + r) (Fintype.card V - G.cliqueNum) #Gᶜ.edgeFinset -
      OAMD.Join.D ((Fintype.card V : ℤ) + r) (Fintype.card V - G.cliqueNum) *
        excess G.Adj univ) := by
  let H := join G (Fin r)
  let f := inJoin G (Fin r)
  have cs : size (univ.map f.toEmbedding) = (Fintype.card V : ℤ) := by
    unfold size; rw [card_map, card_univ]
  have su : size (univ : Finset (V ⊕ Fin r)) = (Fintype.card V : ℤ) + r := by
    unfold size; rw [card_univ, Fintype.card_sum, Fintype.card_fin]; push_cast; rfl
  have k : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := fun x y => f.map_rel_iff
  have mi : miss H.Adj (univ.map f.toEmbedding) = 2 * (#Gᶜ.edgeFinset : ℤ) := by
    rw [← missDouble]
    simp only [miss, sum_map, c, d, a, RelEmbedding.coe_toEmbedding, k, f.injective.eq_iff]
  have ex : excess H.Adj (univ.map f.toEmbedding) = excess G.Adj univ := by
    simp only [excess, triples, sum_map, OAMD.Graph.r, tri, distinct3, p, third, c, d, a,
      RelEmbedding.coe_toEmbedding, k, f.injective.eq_iff]
  have un : Universal H.Adj (univ.map f.toEmbedding) univ := fun a _ ha x _ ne =>
    joinUniversal G (Fin r) a (fun ⟨v, hv⟩ => ha (mem_map.mpr ⟨v, mem_univ _, hv⟩)) x ne
  have after := gapAfter (fun x => H.loopless.irrefl x) (fun _ _ h => h.symm)
    (imageMax f) (subset_univ _) un mi
  obtain ⟨-, -, mx⟩ := invariantAll (R := H.Adj) (fun x => H.loopless.irrefl x)
    (fun _ _ h => h.symm) (imageMax f) (subset_univ _) un
  have num : (H.cliqueNum : ℤ) = G.cliqueNum + (size (univ : Finset (V ⊕ Fin r)) -
      size (univ.map f.toEmbedding)) := by
    obtain ⟨⟨c, cu, cc, ce⟩, ct⟩ := mx
    obtain ⟨⟨d, du, dc, de⟩, dt⟩ := maxOf H
    exact le_antisymm (de ▸ ct d du dc) (ce ▸ dt c cu cc)
  have big : 3 ≤ Fintype.card (V ⊕ Fin r) := by rw [Fintype.card_sum]; omega
  rw [← num, ex, cs, su] at after
  rw [← after]
  have den := densityForm H.Adj univ (H.cliqueNum : ℤ) (by rw [su]; omega)
  exact ⟨(slackOf H big).1.symm.trans den.1, (slackOf H big).2.symm.trans den.2⟩

omit [DecidableEq V] in
theorem deficitPos {G : SimpleGraph V} (ne : G ≠ ⊤) : G.cliqueNum < Fintype.card V := by
  have le := G.cliqueNum_le_natCard
  have nq := mt SimpleGraph.cliqueNum_eq_natCard.mp ne
  rw [Nat.card_eq_fintype_card] at le nq
  omega

omit [DecidableEq V] in
theorem cliquePos (G : SimpleGraph V) (three : 3 ≤ Fintype.card V) : 0 < G.cliqueNum := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (G.cliqueNum_ne_zero_of_finite).bot_lt

/-- `6` times the weighted count of triples with two or three missing edges, written with
the numbers of triangles, missing edges and vertices. -/
theorem excessCount (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    excess G.Adj univ = 6 * ((#(G.cliqueFinset 3) : ℤ) +
      #Gᶜ.edgeFinset * (Fintype.card V - 2) - (Fintype.card V).choose 3) := by
  have h := Nat.choose_succ_right_eq (Fintype.card V) 2
  have h2 := Nat.choose_succ_right_eq (Fintype.card V) 1
  have a : ((Fintype.card V).choose 3 : ℤ) * 3 = (Fintype.card V).choose 2 *
      (Fintype.card V - 2) := by zify [show 2 ≤ Fintype.card V by omega] at h; linarith
  have b : ((Fintype.card V).choose 2 : ℤ) * 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_one_right] at h2
    zify [show 1 ≤ Fintype.card V by omega] at h2; linarith
  have c : ((Fintype.card V).choose 3 : ℤ) * 6 =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
    rw [← b]; linarith
  rw [expansion, trianglesSix, missDouble]
  unfold size
  rw [card_univ]
  linarith

/-- **No gaps.** Let `G` be any graph on at least three vertices that is not complete. If its
joins with `i` and with `k` universal vertices satisfy the bound, then for every `j` strictly
between, the join with `j` universal vertices satisfies it strictly. -/
theorem interval (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) {i j k : ℕ} (ij : i < j) (jk : j < k)
    (hi : triangleDensity (join G (Fin i)) ≤ ceiling (join G (Fin i)))
    (hk : triangleDensity (join G (Fin k)) ≤ ceiling (join G (Fin k))) :
    triangleDensity (join G (Fin j)) < ceiling (join G (Fin j)) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  exact (joinForm G three j).2.mpr (OAMD.Turn.between (by omega) (by omega) ij jk
    ((joinForm G three i).1.mp hi) ((joinForm G three k).1.mp hk))

/-- **Upward closed** when `(n - ω)² ≤ 4m`. -/
theorem upward (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (many : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset) {i j : ℕ}
    (ij : i < j) (hi : triangleDensity (join G (Fin i)) ≤ ceiling (join G (Fin i))) :
    triangleDensity (join G (Fin j)) < ceiling (join G (Fin j)) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  zify [hd.le] at many
  have climb : ∀ d : ℕ, triangleDensity (join G (Fin (i+d+1))) < ceiling (join G (Fin (i+d+1))) := by
    intro d
    have step : ∀ q : ℕ, triangleDensity (join G (Fin q)) ≤ ceiling (join G (Fin q)) →
        triangleDensity (join G (Fin (q+1))) < ceiling (join G (Fin (q+1))) := by
      intro q hq
      refine (joinForm G three (q+1)).2.mpr ?_
      push_cast
      rw [← add_assoc]
      exact OAMD.Turn.riseStep (by omega) (by omega) many ((joinForm G three q).1.mp hq)
    induction d with
    | zero => exact step i hi
    | succ d ih => exact step (i+d+1) ih.le
  have := climb (j-i-1)
  rwa [show i+(j-i-1)+1 = j by omega] at this

/-- **Bounded** when `4m < (n - ω)²`: every `r` in the set has `2 (n + r) ≤ h² (h + 2)`. -/
theorem bounded (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (few : 4 * #Gᶜ.edgeFinset < (Fintype.card V - G.cliqueNum) ^ 2) {r : ℕ}
    (hr : triangleDensity (join G (Fin r)) ≤ ceiling (join G (Fin r))) :
    2 * (Fintype.card V + r) ≤
      (Fintype.card V - G.cliqueNum) ^ 2 * (Fintype.card V - G.cliqueNum + 2) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  zify [hd.le] at few ⊢
  by_contra big
  have neg := OAMD.Join.eventuallyNegative (n := (Fintype.card V : ℤ) + r)
    (h := (Fintype.card V : ℤ) - G.cliqueNum) (m := #Gᶜ.edgeFinset) (by omega) (by omega)
    (by omega) few (not_le.mp big)
  have ps := OAMD.Join.positiveD (n := (Fintype.card V : ℤ) + r)
    (h := (Fintype.card V : ℤ) - G.cliqueNum) (by omega) (by omega)
  have ex := excessNonneg (R := G.Adj) (fun x => G.loopless.irrefl x) (fun _ _ h => h.symm) univ
  linarith [mul_nonneg ps.le ex, (joinForm G three r).1.mp hr]

/-- `T + m (n - 2) - C(n,3)`, where `T` counts triangles and `m` counts missing edges. This is
the number of triples with exactly two missing edges plus twice the number with three. -/
def weight (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  #(G.cliqueFinset 3) + #Gᶜ.edgeFinset * ((Fintype.card V : ℤ) - 2) - (Fintype.card V).choose 3

/-- **Never repaired** when `4m = h²` and `12 b ≥ h² (h + 2)`. -/
theorem neverRepaired (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (even : 4 * #Gᶜ.edgeFinset = (Fintype.card V - G.cliqueNum) ^ 2)
    (large : ((Fintype.card V : ℤ) - G.cliqueNum) ^ 2 * (Fintype.card V - G.cliqueNum + 2) ≤
      12 * weight G) (r : ℕ) :
    ceiling (join G (Fin r)) < triangleDensity (join G (Fin r)) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  zify [hd.le] at even
  by_contra low
  have now := (joinForm G three r).1.mp (not_lt.mp low)
  have x := excessCount G three
  refine absurd now (not_le.mpr (OAMD.Turn.never (by omega) (by omega) even ?_))
  rw [x]; unfold weight at large; linarith

/-- The condition that decides which graphs are repaired. -/
def Condition (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Fintype.card V - G.cliqueNum) ^ 2 < 4 * #Gᶜ.edgeFinset ∨
  4 * #Gᶜ.edgeFinset = (Fintype.card V - G.cliqueNum) ^ 2 ∧
    12 * weight G < ((Fintype.card V : ℤ) - G.cliqueNum) ^ 2 * (Fintype.card V - G.cliqueNum + 2)

theorem sufficient (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (good : Condition G) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, triangleDensity (join G (Fin r)) < ceiling (join G (Fin r)) := by
  have hd := deficitPos ne
  have x := excessCount G three
  obtain ⟨N, hN⟩ := OAMD.Turn.always (h := (Fintype.card V : ℤ) - G.cliqueNum)
    (m := #Gᶜ.edgeFinset) (x := excess G.Adj univ) (by
      rcases good with g | ⟨g, s⟩
      · left; zify [hd.le] at g; exact g
      · right; zify [hd.le] at g
        refine ⟨g, ?_⟩
        rw [x]; unfold weight at s; linarith)
  exact ⟨N.toNat, fun r hr => (joinForm G three r).2.mpr (hN _ (by omega))⟩

theorem necessary (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤)
    (often : ∀ r₀ : ℕ, ∃ r ≥ r₀, triangleDensity (join G (Fin r)) ≤ ceiling (join G (Fin r))) :
    Condition G := by
  rcases lt_trichotomy ((Fintype.card V - G.cliqueNum) ^ 2) (4 * #Gᶜ.edgeFinset) with g | g | g
  · exact .inl g
  · refine .inr ⟨g.symm, ?_⟩
    by_contra big
    obtain ⟨r, -, hr⟩ := often 0
    exact absurd hr (not_le.mpr (neverRepaired G three ne g.symm (not_lt.mp big) r))
  · obtain ⟨r, le, hr⟩ := often
      ((Fintype.card V - G.cliqueNum) ^ 2 * (Fintype.card V - G.cliqueNum + 2))
    have := bounded G three ne g hr
    omega

/-- **Which graphs are repaired.** The joins with all large complete graphs satisfy the bound
strictly if and only if `4m > h²`, or `4m = h²` and `12 b < h² (h + 2)`. -/
theorem repaired (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) :
    (∃ r₀ : ℕ, ∀ r ≥ r₀, triangleDensity (join G (Fin r)) < ceiling (join G (Fin r))) ↔
      Condition G :=
  ⟨fun ⟨r₀, all⟩ => necessary G three ne fun s =>
    ⟨max r₀ s, le_max_right _ _, (all _ (le_max_left _ _)).le⟩, sufficient G three ne⟩

/-- It is enough that infinitely many joins satisfy the bound. -/
theorem infinitely (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) :
    (∀ r₀ : ℕ, ∃ r ≥ r₀, triangleDensity (join G (Fin r)) ≤ ceiling (join G (Fin r))) ↔
      Condition G :=
  ⟨necessary G three ne, fun good s =>
    let ⟨r₀, all⟩ := sufficient G three ne good
    ⟨max r₀ s, le_max_right _ _, (all _ (le_max_left _ _)).le⟩⟩

/-- The number of missing edges inside a set of vertices. -/
def missingIn (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  #{e ∈ Gᶜ.edgeFinset | ∀ v ∈ e, v ∈ s}

theorem triplesThrough {x y : V} (ne : x ≠ y) :
    #{s ∈ (univ : Finset V).powersetCard 3 | x ∈ s ∧ y ∈ s} = Fintype.card V - 2 := by
  have two : #({x, y} : Finset V) = 2 := card_pair ne
  rw [← two, ← card_compl]
  symm
  refine card_bij (fun z _ => insert z {x, y}) ?_ ?_ ?_
  · intro z hz
    rw [mem_compl] at hz
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hz, two]⟩, by simp, by simp⟩
  · intro z hz u hu e
    rw [mem_compl] at hz hu
    have : z ∈ insert u ({x, y} : Finset V) := e ▸ mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right hz
  · intro s hs
    obtain ⟨p, xs, ys⟩ := mem_filter.mp hs
    have c := (mem_powersetCard.mp p).2
    have sub : ({x, y} : Finset V) ⊆ s := insert_subset xs (singleton_subset_iff.mpr ys)
    obtain ⟨z, hz⟩ := card_eq_one.mp (show #(s \ {x, y}) = 1 by
      rw [card_sdiff_of_subset sub, c, two])
    have zs : z ∈ s \ {x, y} := hz ▸ mem_singleton_self z
    refine ⟨z, mem_compl.mpr (mem_sdiff.mp zs).2, ?_⟩
    rw [insert_eq, ← hz, sdiff_union_of_subset sub]

theorem noneMissing (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (hs : s ∈ (univ : Finset V).powersetCard 3) :
    missingIn G s = 0 ↔ s ∈ G.cliqueFinset 3 := by
  have c := (mem_powersetCard.mp hs).2
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, missingIn, card_eq_zero,
    filter_eq_empty_iff]
  constructor
  · intro no
    refine ⟨fun x hx y hy ne => ?_, c⟩
    by_contra bad
    refine no (x := s(x, y)) ?_ ?_
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      exact ⟨ne, bad⟩
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hx
      · exact hy
  · rintro ⟨cl, -⟩ e
    induction e using Sym2.ind with
    | _ x y =>
      intro he inside
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
      exact he.2 (cl (inside x (Sym2.mem_mk_left x y)) (inside y (Sym2.mem_mk_right x y)) he.1)

/-- `weight` counts every triple with exactly two missing edges once and every triple with three
missing edges twice: the subtraction below is the truncated one of the natural numbers. -/
theorem weightIsCount (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    weight G = ∑ s ∈ (univ : Finset V).powersetCard 3, ((missingIn G s - 1 : ℕ) : ℤ) := by
  have total : ∑ s ∈ (univ : Finset V).powersetCard 3, missingIn G s =
      #Gᶜ.edgeFinset * (Fintype.card V - 2) := by
    simp only [missingIn, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
      rw [← card_filter, ← triplesThrough he.1]
      congr 1
      ext s
      simp [Sym2.mem_iff]
  have each : ∀ s ∈ (univ : Finset V).powersetCard 3, ((missingIn G s - 1 : ℕ) : ℤ) =
      (missingIn G s : ℤ) - 1 + if s ∈ G.cliqueFinset 3 then 1 else 0 := by
    intro s hs
    have z := noneMissing G hs
    split_ifs with h
    · rw [z.mpr h]; rfl
    · have : missingIn G s ≠ 0 := fun k => h (z.mp k)
      omega
  have tri : ({s ∈ (univ : Finset V).powersetCard 3 | s ∈ G.cliqueFinset 3} : Finset _) =
      G.cliqueFinset 3 := by
    ext s
    rw [mem_filter, and_iff_right_iff_imp]
    intro h
    exact mem_powersetCard.mpr ⟨subset_univ _, (SimpleGraph.mem_cliqueFinset_iff.mp h).card_eq⟩
  rw [sum_congr rfl each, sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, total, sum_boole, tri,
    sum_const, card_powersetCard, card_univ]
  unfold weight
  push_cast [show 2 ≤ Fintype.card V by omega]
  simp
  ring

theorem atMostThree (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (hs : s ∈ (univ : Finset V).powersetCard 3) : missingIn G s ≤ 3 := by
  obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
  refine (card_le_card (t := {s(x, y), s(x, z), s(y, z)}) ?_).trans card_le_three
  intro e he
  obtain ⟨mem, inside⟩ := mem_filter.mp he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at mem
    have hu := inside u (Sym2.mem_mk_left u v)
    have hv := inside v (Sym2.mem_mk_right u v)
    simp only [mem_insert, mem_singleton] at hu hv ⊢
    have := mem.1
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all [Sym2.eq_swap]

/-- **The meaning of `weight`**: triples with exactly two missing edges, plus twice the triples
with three. -/
theorem weightMeaning (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    weight G = #{s ∈ (univ : Finset V).powersetCard 3 | missingIn G s = 2} +
      2 * (#{s ∈ (univ : Finset V).powersetCard 3 | missingIn G s = 3} : ℤ) := by
  rw [weightIsCount G three, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have k := atMostThree G hs
  generalize missingIn G s = q at k
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals simp

end OAMD.Simple

/-! ## Two explicit graphs -/

namespace OAMD.Examples
open Finset OAMD.Graph OAMD.Simple

/-- The complement of a graph on `Fin n` whose edges `x < y` are listed by `p`. -/
def without (n : ℕ) (p : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ p x y = false ∧ p y x = false
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (p : ℕ → ℕ → Bool) : DecidableRel (without n p).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ p x y = false ∧ p y x = false))

/-- One single edge, a star with 15 leaves, three triangles and a five-cycle. -/
def pieces (x y : ℕ) : Bool :=
  (x == 0 && y == 1) || (x == 2 && 3 ≤ y && y ≤ 17) ||
  (18 ≤ x && x < y && y ≤ 26 && x / 3 == y / 3) ||
  (27 ≤ x && y ≤ 31 && (y == x + 1 || (x == 27 && y == 31)))

/-- A star with 16 leaves and nine single edges. -/
def starAndEdges (x y : ℕ) : Bool :=
  (x == 0 && 1 ≤ y && y ≤ 16) || (17 ≤ x && y ≤ 34 && x % 2 == 1 && y == x + 1)

/-- The complement of `pieces`, on 32 vertices. -/
abbrev window : SimpleGraph (Fin 32) := without 32 pieces
/-- The complement of `starAndEdges`, on 35 vertices. -/
abbrev hopeless : SimpleGraph (Fin 35) := without 35 starAndEdges

theorem windowMissing : #windowᶜ.edgeFinset = 30 := by
  have a : miss window.Adj univ = 60 := by decide +kernel
  have b := missDouble window
  omega

theorem windowTriangles : #(window.cliqueFinset 3) = 4176 := by
  have a : triangles window.Adj univ = 25056 := by decide +kernel
  have b := trianglesSix window
  omega

theorem hopelessMissing : #hopelessᶜ.edgeFinset = 25 := by
  have a : miss hopeless.Adj univ = 50 := by decide +kernel
  have b := missDouble hopeless
  omega

theorem hopelessTriangles : #(hopeless.cliqueFinset 3) = 5840 := by
  have a : triangles hopeless.Adj univ = 35040 := by decide +kernel
  have b := trianglesSix hopeless
  omega

/-- A clique with at most `f i` vertices in class `i` has at most `∑ f i` vertices. -/
theorem classes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (part : V → Fin k) (f : Fin k → ℕ)
    (small : ∀ c : Finset V, G.IsClique c → ∀ i, #{v ∈ c | part v = i} ≤ f i) :
    G.cliqueNum ≤ ∑ i, f i := by
  obtain ⟨c, hc⟩ := G.exists_isNClique_cliqueNum
  rw [← hc.card_eq, card_eq_sum_card_fiberwise (f := part) (t := univ) (fun _ _ => by simp)]
  exact sum_le_sum fun i _ => small c hc.isClique i

theorem windowClique : window.cliqueNum = 21 := by
  apply le_antisymm
  · let part : Fin 32 → Fin 20 := fun x =>
      if x.val ≤ 1 then 0 else if x.val ≤ 3 then 1 else if h : x.val ≤ 17 then ⟨x.val-2, by omega⟩
      else if x.val ≤ 20 then 16 else if x.val ≤ 23 then 17 else if x.val ≤ 26 then 18 else 19
    have pair : ∀ x y : Fin 32, part x = part y → part x ≠ 19 → ¬ window.Adj x y := by
      decide +kernel
    have trip : ∀ x y z : Fin 32, part x = 19 → part y = 19 → part z = 19 →
        ¬ (window.Adj x y ∧ window.Adj x z ∧ window.Adj y z) := by decide +kernel
    refine (classes window part (fun i => if i = 19 then 2 else 1) ?_).trans (by decide)
    intro c cl i
    split_ifs with h
    · subst h
      by_contra big
      obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (not_le.mp big)
      simp only [mem_filter] at hx hy hz
      exact trip x y z hx.2 hy.2 hz.2 ⟨cl hx.1 hy.1 xy, cl hx.1 hz.1 xz, cl hy.1 hz.1 yz⟩
    · refine card_le_one.mpr fun x hx y hy => ?_
      simp only [mem_filter] at hx hy
      by_contra xy
      exact pair x y (hx.2.trans hy.2.symm) (hx.2 ▸ h) (cl hx.1 hy.1 xy)
  · let c : Finset (Fin 32) := {x | x.val = 0 ∨ (3 ≤ x.val ∧ x.val ≤ 18) ∨ x.val = 21 ∨
      x.val = 24 ∨ x.val = 27 ∨ x.val = 29}
    have cl : window.IsClique c := by
      have : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → window.Adj x y := by decide +kernel
      exact fun x hx y hy ne => this x hx y hy ne
    have card : #c = 21 := by decide +kernel
    exact card ▸ SimpleGraph.IsClique.card_le_cliqueNum (t := c) cl

theorem hopelessClique : hopeless.cliqueNum = 25 := by
  apply le_antisymm
  · let part : Fin 35 → Fin 25 := fun x =>
      if x.val = 0 then 0 else if h : x.val ≤ 16 then ⟨x.val-1, by omega⟩
      else ⟨16 + (x.val-17)/2, by omega⟩
    have pair : ∀ x y : Fin 35, part x = part y → ¬ hopeless.Adj x y := by decide +kernel
    refine (classes hopeless part (fun _ => 1) ?_).trans (by decide)
    intro c cl i
    refine card_le_one.mpr fun x hx y hy => ?_
    simp only [mem_filter] at hx hy
    by_contra xy
    exact pair x y (hx.2.trans hy.2.symm) (cl hx.1 hy.1 xy)
  · let c : Finset (Fin 35) := {x | (1 ≤ x.val ∧ x.val ≤ 16) ∨ (17 ≤ x.val ∧ x.val % 2 = 1)}
    have cl : hopeless.IsClique c := by
      have : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → hopeless.Adj x y := by decide +kernel
      exact fun x hx y hy ne => this x hx y hy ne
    have card : #c = 25 := by decide +kernel
    exact card ▸ SimpleGraph.IsClique.card_le_cliqueNum (t := c) cl

theorem windowProper : window ≠ ⊤ := by
  intro h
  have : ¬ window.Adj 0 1 := by decide
  rw [h] at this
  exact this (by decide)

theorem hopelessProper : hopeless ≠ ⊤ := by
  intro h
  have : ¬ hopeless.Adj 0 1 := by decide
  rw [h] at this
  exact this (by decide)

/-- **`4m = h²` alone does not repair a graph.** No join of `hopeless` satisfies the bound. -/
theorem hopelessNever (r : ℕ) :
    ceiling (join hopeless (Fin r)) < triangleDensity (join hopeless (Fin r)) := by
  refine neverRepaired hopeless (by simp) hopelessProper ?_ ?_ r
  · rw [hopelessMissing, hopelessClique, Fintype.card_fin]; norm_num
  · unfold weight
    rw [hopelessMissing, hopelessClique, hopelessTriangles, Fintype.card_fin,
      show Nat.choose 35 3 = 6545 by decide +kernel]
    norm_num

theorem windowForm (r : ℕ) :
    triangleDensity (join window (Fin r)) ≤ ceiling (join window (Fin r)) ↔
      0 ≤ OAMD.Turn.F (32 + r) 11 30 696 := by
  have h := (joinForm window (by simp) r).1
  rw [excessCount window (by simp), windowMissing, windowClique, windowTriangles, Fintype.card_fin,
    show Nat.choose 32 3 = 4960 by decide +kernel] at h
  norm_num at h
  unfold OAMD.Turn.F
  rw [h, sub_nonneg]

/-- **Repaired and then broken again.** The join of `window` with `r` universal vertices
satisfies the bound exactly for `r = 9, …, 16`. -/
theorem windowExactly (r : ℕ) :
    triangleDensity (join window (Fin r)) ≤ ceiling (join window (Fin r)) ↔ 9 ≤ r ∧ r ≤ 16 := by
  have a8 : ¬ triangleDensity (join window (Fin 8)) ≤ ceiling (join window (Fin 8)) := by
    rw [windowForm]; decide +kernel
  have a9 : triangleDensity (join window (Fin 9)) ≤ ceiling (join window (Fin 9)) := by
    rw [windowForm]; decide +kernel
  have a16 : triangleDensity (join window (Fin 16)) ≤ ceiling (join window (Fin 16)) := by
    rw [windowForm]; decide +kernel
  have a17 : ¬ triangleDensity (join window (Fin 17)) ≤ ceiling (join window (Fin 17)) := by
    rw [windowForm]; decide +kernel
  have gap := @interval _ _ _ window _ (by simp) windowProper
  constructor
  · intro hr
    constructor
    · by_contra lo
      rcases (show r ≤ 8 by omega).eq_or_lt with e | l
      · subst e; exact a8 hr
      · exact a8 (gap l (by norm_num) hr a9).le
    · by_contra hi
      rcases (show 17 ≤ r by omega).eq_or_lt with e | l
      · subst e; exact a17 hr
      · exact a17 (gap (by norm_num) l a16 hr).le
  · rintro ⟨lo, hi⟩
    rcases lo.eq_or_lt with e | l
    · subst e; exact a9
    rcases hi.eq_or_lt with e | l'
    · subst e; exact a16
    · exact (gap l l' a9 a16).le

end OAMD.Examples
