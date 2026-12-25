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
# Adding universal vertices preserves a triangle-density bound

Final statements, in Mathlib's language for finite simple graphs (namespace `OAMD.Simple`):

* `universalVertices`: the bound survives the addition of universal vertices to a graph with
  no induced four-cycle, strictly unless the graph is complete or nothing is added.
* `missingEdges`: `h (h + 2) ≤ 4 m` for such graphs.
* `strictJoins`, `allJoins`: the general form and the characterisation for arbitrary graphs.
* `threshold`, `explicit`, `eventually`: the bound holds after enough universal vertices.

The proofs first work with a symmetric loopless relation `R` restricted to a finite set `s`,
using sums over ordered pairs and ordered triples. Each edge is then counted twice and each
triangle six times.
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

theorem degreeSum (loop : ∀ x, ¬ R x x) (free : Free R s) (ub : Upper R s w)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (no : ¬ R x y)
    (sym : ∀ x y, R x y → R y x) :
    size s - w ≤ deg R s x + deg R s y := by
  let u := s.filter fun z => R x z ∧ R y z
  have k := ub u (filter_subset _ _) (free x hx y hy ne no)
  have bound : (∑ _z ∈ s, (1:ℤ)) ≤ ∑ z ∈ s,
      (c R x z + c R y z + (if R x z ∧ R y z then (1:ℤ) else 0)) := by
    refine sum_le_sum fun z _ => ?_
    by_cases X : z = x
    · subst z
      have back : ¬ R y x := fun h => no (sym y x h)
      simp [c,d,a,ne,back,loop]
    by_cases Y : z = y
    · subst z
      simp [c,d,a,Ne.symm ne,no,loop]
    by_cases p : R x z <;> by_cases q : R y z <;> simp [c,d,a,X,Y,p,q]
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at bound
  unfold deg size
  change (s.card : ℤ) ≤ _ + (u.card : ℤ) at bound
  linarith

theorem delete (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    {x : α} (hx : x ∈ s) : miss R s = miss R (s.erase x) + 2*deg R s x := by
  have h := notMem_erase x s
  have e : (∑ y ∈ s.erase x, c R y x) = ∑ y ∈ s.erase x, c R x y := by
    apply sum_congr rfl
    intro y _
    simp only [c, d, a, eq_comm (a := x), show R y x ↔ R x y from ⟨sym y x, sym x y⟩]
  have d₀ : c R x x = 0 := by simp [c, d, a, loop]
  have g : deg R s x = ∑ y ∈ s.erase x, c R x y := by
    conv => lhs; rw [← insert_erase hx]
    simp only [deg, sum_insert h,d₀,zero_add]
  rw [g]
  conv => lhs; rw [← insert_erase hx]
  unfold miss
  simp only [sum_insert h, sum_add_distrib, e, d₀]
  ring

theorem rounding (m h : ℤ) (weak : h^2+2*h-1 ≤ 4*m) :
    h*(h+2) ≤ 4*m := by
  rcases (show ∃ k : ℤ, h = 2*k ∨ h = 2*k+1 from ⟨h/2, by omega⟩) with ⟨k,e|e⟩
  · subst h
    have : k^2+k ≤ m := by
      have : 4*(k^2+k)-1 ≤ 4*m := by linarith
      omega
    linarith
  · subst h
    have : k^2+2*k+1 ≤ m := by
      have : 4*(k^2+2*k)+2 ≤ 4*m := by linarith
      omega
    linarith

/-- The missing-edge lemma for relations. -/
theorem deficit (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (free : Free R s) (ub : Upper R s w) (le : w ≤ size s) :
    (size s-w)*(size s-w+2) ≤ 2*miss R s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨m, hm, e⟩ := evenMiss loop sym s
    rcases le.eq_or_lt with eq|lt
    · rw [eq, e]; simp; omega
    have bad : ¬ Clique R s := fun cl => (not_le.mpr lt) (ub _ (Subset.refl _) cl)
    unfold Clique at bad
    push Not at bad
    obtain ⟨x,hx,y,hy,ne,no⟩ := bad
    have ds := degreeSum loop free ub hx hy ne no sym
    have pick : ∃ z ∈ s, size s-w ≤ 2*deg R s z := by
      by_cases a : size s-w ≤ 2*deg R s x
      · exact ⟨x,hx,a⟩
      · exact ⟨y,hy,by omega⟩
    obtain ⟨z,hz,p⟩ := pick
    have u : Upper R (s.erase z) w :=
      fun v sub => ub v (Subset.trans sub (erase_subset _ _))
    have f : Free R (s.erase z) := by
      intro a ha b hb ne no
      have cl := free a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne no
      have sub : (s.erase z).filter (fun i => R a i ∧ R b i) ⊆
          s.filter (fun i => R a i ∧ R b i) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      exact fun i hi j hj => cl i (sub hi) j (sub hj)
    have n : size (s.erase z) = size s - 1 := by
      unfold size
      have pos := card_pos.mpr (show s.Nonempty from ⟨z,hz⟩)
      rw [card_erase_of_mem hz]
      omega
    have small := ih _ (erase_ssubset hz) f u (by omega)
    rw [n] at small
    have del := delete loop sym hz
    rw [e]
    have rounded := rounding m (size s-w) (by linarith only [small, del, e, p])
    linarith only [rounded]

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

theorem freeInsert (sym : ∀ x y, R x y → R y x) (free : Free R s)
    {u : α} (adj : ∀ x ∈ s, R u x) : Free R (insert u s) := by
  intro x hx y hy ne no
  rcases mem_insert.mp hx with ex|mx <;> rcases mem_insert.mp hy with ey|my
  · exact False.elim (ne (ex.trans ey.symm))
  · subst x; exact False.elim (no (adj y my))
  · subst y; exact False.elim (no (sym _ _ (adj x mx)))
  · rw [filter_insert, ite_eq_left ⟨sym _ _ (adj x mx), sym _ _ (adj y my)⟩]
    exact addClique sym (free x mx y my ne no) fun z hz _ => adj z (mem_filter.mp hz).1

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

theorem slope {x y : ℚ} (lo : 0 < y) (lt : y < x) (hi : x < 1) :
    f x - f y ≤ x-y ∧ x*f x-y*f y ≤ 2*(x-y) := by
  have dx : 1 < 2-x^2 := by nlinarith
  have dy : 1 < 2-y^2 := by nlinarith
  have px : 0 < 2-x^2 := by linarith
  have py : 0 < 2-y^2 := by linarith
  have den : 1 ≤ (2-x^2)*(2-y^2) := by nlinarith
  have z : 2*x+2*y-x*y-2 ≤ 1 := by nlinarith
  have b : f x - f y ≤ x-y := by
    unfold f
    rw [div_sub_div _ _ px.ne' py.ne']
    apply (div_le_iff₀ (mul_pos px py)).mpr
    linarith only [mul_le_mul_of_nonneg_left (z.trans den) (sub_nonneg.mpr lt.le)]
  refine ⟨b, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left b lo.le,
    mul_le_mul_of_nonneg_left (rangeF (lo.trans lt) hi).2 (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_right (lt.trans hi).le (sub_nonneg.mpr lt.le)]


/-- The threshold strictly increases with the number of vertices. -/
theorem growth {n h m : ℚ} (n3 : 3 ≤ n) (hh : 0 < h) (hn : h < n)
    (g : h^2 ≤ 4*m) : B n h m < B (n+1) h m := by
  let x := h/n
  let y := h/(n+1)
  let p := 1-2/n
  let q := 1-2/(n+1)
  have np := hh.trans hn
  have nn : 0 < n+1 := by linarith
  have yl : 0 < y := div_pos hh nn
  have xy : y < x := (div_lt_div_iff₀ nn np).mpr (by linarith)
  have xh : x < 1 := (div_lt_iff₀ np).mpr (by linarith)
  have pp : 0 < p := sub_pos.mpr ((div_lt_iff₀ np).mpr (by linarith))
  have pq : p < q := sub_lt_sub_left ((div_lt_div_iff₀ nn np).mpr (by linarith)) 1
  have ph : p < 1 := sub_lt_self 1 (div_pos (by norm_num) np)
  have rel : (q-p)*h = 2*(x-y) := by
    unfold q p x y
    ring
  have dist : h*(x-y) < 1 := by
    have id : h*(x-y) = x*y := by
      unfold x y
      field_simp
      ring
    rw [id]
    nlinarith
  obtain ⟨a,b⟩ := slope yl xy xh
  have fx := (rangeF (yl.trans xy) xh).1
  have fy := (rangeF yl (xy.trans xh)).1
  have xl := yl.trans xy
  have A : p*(2*n+h*x*f x) < q*(2*(n+1)+h*y*f y) := by
    have k : 2*n+h*x*f x < 2*(n+1)+h*y*f y := by
      linarith only [dist,mul_le_mul_of_nonneg_left b hh.le]
    exact (mul_lt_mul_of_pos_left k pp).trans (mul_lt_mul_of_pos_right pq (by positivity))
  have C : p*(h+2*f x) < q*(h+2*f y) := by
    linarith only [rel,mul_le_mul_of_nonneg_left a pp.le,
      mul_pos (sub_pos.mpr pq) fy, mul_lt_mul_of_pos_right ph (sub_pos.mpr xy)]
  have main : piece n h (4*m-h^2) < piece (n+1) h (4*m-h^2) := by
    change p*((4*m-h^2)*(2*n+h*x*f x)+h^2*(h+2*f x)) <
      q*((4*m-h^2)*(2*(n+1)+h*y*f y)+h^2*(h+2*f y))
    linarith only [mul_le_mul_of_nonneg_left A.le (sub_nonneg.mpr g),
      mul_lt_mul_of_pos_left C (sq_pos_of_pos hh)]
  rw [← splitB hh hn, ← splitB hh (show h < n+1 by linarith)] at main
  linarith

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

theorem strictStep {n h m b : ℤ} (n3 : 3 ≤ n) (hh : 1 ≤ h) (hn : h < n)
    (g : h^2 ≤ 4*m) (up : 0 ≤ E n h m - D n h*b) :
    0 < E (n+1) h m - D (n+1) h*b := by
  have next : h < n+1 := by omega
  have p : (0 : ℚ) < D n h := by exact_mod_cast positiveD hh hn
  have p' : (0 : ℚ) < D (n+1) h := by exact_mod_cast positiveD hh next
  have start : (b : ℚ) ≤ (E n h m : ℚ) / (D n h : ℚ) := by
    apply (le_div_iff₀ p).mpr
    exact_mod_cast (show b * D n h ≤ E n h m by linarith)
  have grow := growth (n:=(n:ℚ)) (h:=(h:ℚ)) (m:=(m:ℚ)) (by exact_mod_cast n3)
    (by exact_mod_cast (show 0 < h by omega)) (by exact_mod_cast hn) (by exact_mod_cast g)
  have finish : (b : ℚ) < (E (n+1) h m : ℚ) / (D (n+1) h : ℚ) := by
    rw [ratio hh hn] at start
    rw [ratio hh next, Int.cast_add, Int.cast_one]
    linarith
  have e : b * D (n+1) h < E (n+1) h m := by exact_mod_cast (lt_div_iff₀ p').mp finish
  linarith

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

theorem advance {n h m b : ℤ} (n3 : 3 ≤ n) (hh : 0 ≤ h) (hn : h < n)
    (hm : 0 ≤ m) (lo : h^2 ≤ 4*m) (up : 0 ≤ E n h m - D n h*b) :
    0 ≤ E (n+1) h m - D (n+1) h*b ∧
    (0 < h → 0 < E (n+1) h m - D (n+1) h*b) := by
  rcases hh.eq_or_lt with e|l
  · subst h
    have p : 0 < n := by omega
    have dp : 0 < D n 0 := by unfold D; simp; positivity
    have dp' : 0 < D (n+1) 0 := by unfold D; simp; positivity
    have k : b ≤ (n-2)*4*m := by
      apply le_of_mul_le_mul_left _ dp
      unfold E at up
      linarith only [up]
    refine ⟨?_, by omega⟩
    unfold E
    linarith only [mul_le_mul_of_nonneg_left k dp'.le, mul_nonneg hm dp'.le]
  · have bnd := strictStep n3 (by omega) hn lo up
    exact ⟨by linarith, fun _ => by linarith⟩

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

theorem advanceGraph (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (n3 : 3 ≤ size s) (wc : MaximalSize R s w) (free : Free R s)
    (up : 0 ≤ gap R s w) {u : α} (hu : u ∉ s) (adj : ∀ x ∈ s, R u x) :
    0 ≤ gap R (insert u s) (w+1) ∧
    (w < size s → 0 < gap R (insert u s) (w+1)) := by
  obtain ⟨m, hm, e⟩ := evenMiss loop sym s
  obtain ⟨e', b'⟩ := invariant loop sym hu adj
  obtain ⟨wl, wu⟩ := rangeW n3 wc
  rw [normalize e] at up
  have lb := deficit loop sym free (w:=w) wc.2 wu
  rw [e] at lb
  have step := advance n3 (sub_nonneg.mpr wu) (by omega) hm (by nlinarith) up
  have n : size (insert u s) = size s + 1 := by simp [size, card_insert_of_notMem hu]
  rw [normalize (e'.trans e), n, b', show size s + 1 - (w+1) = size s - w by ring]
  exact ⟨step.1, fun lt => step.2 (by omega)⟩

theorem extend (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (n3 : 3 ≤ size s) (wc : MaximalSize R s w) (free : Free R s)
    (up : 0 ≤ gap R s w) (sub : s ⊆ t) (univ : Universal R s t) :
    Free R t ∧ MaximalSize R t (w + (size t - size s)) ∧
    0 ≤ gap R t (w + (size t - size s)) ∧
    (w < size s → s ≠ t → 0 < gap R t (w + (size t - size s))) := by
  suffices all : ∀ v : Finset α, v ⊆ t \ s →
      Free R (s ∪ v) ∧ MaximalSize R (s ∪ v) (w + (size (s ∪ v) - size s)) ∧
      0 ≤ gap R (s ∪ v) (w + (size (s ∪ v) - size s)) ∧
      (w < size s → s ≠ s ∪ v → 0 < gap R (s ∪ v) (w + (size (s ∪ v) - size s))) by
    have eq : s ∪ (t \ s) = t := by
      ext x
      simp only [mem_union, mem_sdiff]
      by_cases h : x ∈ s
      · simp [h, sub h]
      · simp [h]
    have final := all _ (Subset.refl (t \ s))
    rwa [eq] at final
  intro v
  induction v using Finset.induction_on with
  | empty => simp [wc, free, up]
  | @insert u v hu ih =>
    intro inc
    obtain ⟨inT,outS⟩ := mem_sdiff.mp (inc (mem_insert_self _ _))
    have inc' : v ⊆ t \ s := fun _ h => inc (mem_insert_of_mem h)
    obtain ⟨fv, mv, gv, _⟩ := ih inc'
    have out : u ∉ s ∪ v := fun h => (mem_union.mp h).elim outS hu
    have adj : ∀ x ∈ s ∪ v, R u x := by
      intro x hx
      have xt := (mem_union.mp hx).elim (fun h => sub h) (fun h => (mem_sdiff.mp (inc' h)).1)
      exact univ u inT outS x xt (fun e => out (e.symm ▸ hx))
    have n : size s ≤ size (s ∪ v) := by
      unfold size
      exact_mod_cast (card_le_card (show s ⊆ s ∪ v from fun _ h => mem_union.mpr (.inl h)))
    have step := advanceGraph loop sym (n3.trans n) mv fv gv out adj
    have eq : s ∪ insert u v = insert u (s ∪ v) := by
      ext x
      simp
    have nz : size (insert u (s ∪ v)) = size (s ∪ v) + 1 := by
      simp [size, card_insert_of_notMem out]
    rw [eq, nz, show w + (size (s ∪ v) + 1 - size s) = w + (size (s ∪ v) - size s) + 1 by ring]
    exact ⟨freeInsert sym fv adj, maxInsert sym mv out adj, step.1, fun lt _ => step.2 (by omega)⟩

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

/-- The main theorem for relations, in rational densities. -/
theorem joinDensity (loop : ∀ x, ¬ R x x) (sym : ∀ x y, R x y → R y x)
    (n3 : 3 ≤ size s) (wc : MaximalSize R s w) (free : Free R s)
    (up : 0 ≤ slack R s w) (sub : s ⊆ t) (univ : Universal R s t) :
    Free R t ∧ MaximalSize R t (w + (size t - size s)) ∧
    0 ≤ slack R t (w + (size t - size s)) ∧
    (w < size s → s ≠ t → 0 < slack R t (w + (size t - size s))) := by
  have nt : size s ≤ size t := by unfold size; exact_mod_cast card_le_card sub
  obtain ⟨f,m,l,b⟩ := extend loop sym n3 wc free ((densityForm R s w n3).1.mp up) sub univ
  have e := densityForm R t (w + (size t - size s)) (n3.trans nt)
  exact ⟨f,m,e.1.mpr l,fun h ne => e.2.mpr (b h ne)⟩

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

/-- An explicit number of vertices beyond which the threshold exceeds a given excess. -/
theorem enough {n h m x : ℤ} (n3 : 3 ≤ n) (hh : 1 ≤ h) (hn : h < n) (g : h^2 ≤ 4*m)
    (large : x ≤ (4*m-h^2)*(n-2)) : 0 < E n h m - D n h*x := by
  have p : (0 : ℚ) < D n h := by exact_mod_cast positiveD hh hn
  have h0 : (0:ℚ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn' : (h:ℚ) < n := by exact_mod_cast hn
  have np : (0:ℚ) < n := h0.trans hn'
  have three : (3:ℚ) ≤ n := by exact_mod_cast n3
  have F := rangeF (div_pos h0 np) ((div_lt_iff₀ np).mpr (by linarith : (h:ℚ) < 1*n))
  have g' : (0:ℚ) ≤ 4*m-h^2 := by exact_mod_cast sub_nonneg.mpr g
  have P : (0:ℚ) < 1-2/n := sub_pos.mpr ((div_lt_iff₀ np).mpr (by linarith))
  have low : (4*(m:ℚ)-h^2)*(n-2) < 6*B n h m := by
    have s := splitB h0 hn' (m:ℚ)
    have i : (1-2/(n:ℚ))*((4*m-h^2)*(2*n)) = 2*((4*(m:ℚ)-h^2)*(n-2)) := by
      field_simp
    have k : (1-2/(n:ℚ))*((4*m-h^2)*(2*n)) < piece n h (4*m-h^2) := by
      unfold piece
      refine mul_lt_mul_of_pos_left ?_ P
      have u : 0 ≤ (4*(m:ℚ)-h^2)*(h*(h/n)*f (h/n)) :=
        mul_nonneg g' (mul_nonneg (mul_nonneg h0.le (div_pos h0 np).le) F.1.le)
      have v : 0 < (h:ℚ)^2*(h+2*f (h/n)) := by have := F.1; positivity
      linarith
    linarith
  rw [← ratio hh hn] at low
  have big : (x:ℚ) ≤ (4*(m:ℚ)-h^2)*(n-2) := by exact_mod_cast large
  have z := (lt_div_iff₀ p).mp (big.trans_lt low)
  have : x * D n h < E n h m := by exact_mod_cast z
  linarith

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

theorem climb {n h m b : ℤ} (n3 : 3 ≤ n) (hh : 1 ≤ h) (hn : h < n) (g : h^2 ≤ 4*m)
    (up : 0 ≤ E n h m - D n h*b) (r : ℕ) : 0 ≤ E (n+r) h m - D (n+r) h*b := by
  induction r with
  | zero => simpa using up
  | succ r ih =>
    have z := strictStep (n := n+r) (by omega) hh (by omega) g ih
    push_cast
    rw [← add_assoc]
    exact z.le

end OAMD.Join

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

omit [Fintype V] [DecidableEq V] in
theorem freeOf {G : SimpleGraph V} [DecidableRel G.Adj]
    (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G) (s : Finset V) : Free G.Adj s := by
  intro x _ y _ ne no z hz u hu zu
  obtain ⟨-, xz, yz⟩ := mem_filter.mp hz
  obtain ⟨-, xu, yu⟩ := mem_filter.mp hu
  by_contra bad
  apply free
  have no' : ¬ G.Adj y x := fun h => no h.symm
  have bad' : ¬ G.Adj u z := fun h => bad h.symm
  have := xz.ne; have := yz.ne; have := xu.ne; have := yu.ne
  refine ⟨⟨⟨![x, z, y, u], ?_⟩, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j
    change G.Adj (![x, z, y, u] i) (![x, z, y, u] j) ↔ _
    fin_cases i <;> fin_cases j <;> first
      | exact iff_of_true xz (by decide) | exact iff_of_true xz.symm (by decide)
      | exact iff_of_true yz (by decide) | exact iff_of_true yz.symm (by decide)
      | exact iff_of_true xu (by decide) | exact iff_of_true xu.symm (by decide)
      | exact iff_of_true yu (by decide) | exact iff_of_true yu.symm (by decide)
      | exact iff_of_false no (by decide) | exact iff_of_false no' (by decide)
      | exact iff_of_false bad (by decide) | exact iff_of_false bad' (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)

omit [DecidableEq V] in
theorem noSquareOf {G : SimpleGraph V} [DecidableRel G.Adj] (free : Free G.Adj univ) :
    ¬ (SimpleGraph.cycleGraph 4).IsIndContained G := by
  rintro ⟨g⟩
  have k : ∀ i j, G.Adj (g i) (g j) ↔ (SimpleGraph.cycleGraph 4).Adj i j := fun i j => g.map_rel_iff
  have n02 : g 0 ≠ g 2 := fun h => absurd (g.injective h) (by decide)
  have n13 : g 1 ≠ g 3 := fun h => absurd (g.injective h) (by decide)
  have := free (g 0) (mem_univ _) (g 2) (mem_univ _) n02 (by rw [k]; decide)
    (g 1) (mem_filter.mpr ⟨mem_univ _, (k _ _).mpr (by decide), (k _ _).mpr (by decide)⟩)
    (g 3) (mem_filter.mpr ⟨mem_univ _, (k _ _).mpr (by decide), (k _ _).mpr (by decide)⟩) n13
  rw [k] at this
  exact absurd this (by decide)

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

omit [DecidableEq V] [Fintype V] [Fintype U] [DecidableEq U] in
theorem imageFree {G : SimpleGraph V} {H : SimpleGraph U} [DecidableRel H.Adj] (f : G ↪g H)
    (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G) (s : Finset V) :
    Free H.Adj (s.map f.toEmbedding) := by
  classical
  have k : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := fun x y => f.map_rel_iff
  have g := freeOf free s
  intro _ px _ py ne no _ pz _ pu zu
  obtain ⟨qz, xz, yz⟩ := mem_filter.mp pz
  obtain ⟨qu, xu, yu⟩ := mem_filter.mp pu
  obtain ⟨x, hx, rfl⟩ := mem_map.mp px
  obtain ⟨y, hy, rfl⟩ := mem_map.mp py
  obtain ⟨z, hz, rfl⟩ := mem_map.mp qz
  obtain ⟨u, hu, rfl⟩ := mem_map.mp qu
  exact (k z u).mpr (g x hx y hy (fun h => ne (h ▸ rfl)) (fun h => no ((k x y).mpr h))
    z (mem_filter.mpr ⟨hz, (k x z).mp xz, (k y z).mp yz⟩)
    u (mem_filter.mpr ⟨hu, (k x u).mp xu, (k y u).mp yu⟩) fun h => zu (h ▸ rfl))

/-- **Main theorem in Mathlib's language.** Let `G` have at least three vertices, no induced
four-cycle, and satisfy the triangle bound. Let `H` contain `G` as an induced subgraph, with
every vertex outside `G` adjacent to all other vertices of `H`. Then `H` has no induced
four-cycle, its clique number grows by the number of new vertices, and it satisfies the
bound. The bound is strict if `G` is not complete and there is at least one new vertex. -/
theorem universalVertices (G : SimpleGraph V) (H : SimpleGraph U) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G ↪g H)
    (universal : ∀ a, a ∉ Set.range f → ∀ x, a ≠ x → H.Adj a x)
    (three : 3 ≤ Fintype.card V)
    (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G)
    (bound : triangleDensity G ≤ ceiling G) :
    ¬ (SimpleGraph.cycleGraph 4).IsIndContained H ∧
    H.cliqueNum + Fintype.card V = G.cliqueNum + Fintype.card U ∧
    triangleDensity H ≤ ceiling H ∧
    (G ≠ ⊤ → Fintype.card V < Fintype.card U → triangleDensity H < ceiling H) := by
  have big : Fintype.card V ≤ Fintype.card U := Fintype.card_le_of_injective f f.injective
  have cs : (univ.map f.toEmbedding).card = Fintype.card V := by rw [card_map, card_univ]
  obtain ⟨fr, mx, wk, st⟩ := joinDensity (R := H.Adj) (s := univ.map f.toEmbedding) (t := univ)
    (w := (G.cliqueNum : ℤ)) (fun x => H.loopless.irrefl x) (fun _ _ h => h.symm)
    (by unfold size; rw [cs]; exact_mod_cast three) (imageMax f) (imageFree f free univ)
    (by rw [imageSlack]; exact (slackOf G three).1.mpr bound) (subset_univ _)
    (fun a _ ha x _ ne => universal a (fun ⟨v, hv⟩ => ha (mem_map.mpr ⟨v, mem_univ _, hv⟩)) x ne)
  have sz : size (univ.map f.toEmbedding) = (Fintype.card V : ℤ) := by unfold size; rw [cs]
  have su : size (univ : Finset U) = (Fintype.card U : ℤ) := by unfold size; rw [card_univ]
  have num : (H.cliqueNum : ℤ) = G.cliqueNum + (size (univ : Finset U) -
      size (univ.map f.toEmbedding)) := by
    obtain ⟨⟨c, cu, cc, ce⟩, ct⟩ := mx
    obtain ⟨⟨d, du, dc, de⟩, dt⟩ := maxOf H
    exact le_antisymm (de ▸ ct d du dc) (ce ▸ dt c cu cc)
  rw [← num] at wk st
  have key := slackOf H (three.trans big)
  refine ⟨noSquareOf fr, ?_, key.1.mp wk, fun ne lt => key.2.mp (st ?_ ?_)⟩
  · rw [sz, su] at num; omega
  · have le := G.cliqueNum_le_natCard
    have nq := mt SimpleGraph.cliqueNum_eq_natCard.mp ne
    rw [Nat.card_eq_fintype_card] at le nq
    rw [sz]; omega
  · intro h
    rw [h, card_univ] at cs
    omega

theorem missDouble (G : SimpleGraph V) [DecidableRel G.Adj] :
    miss G.Adj univ = 2 * (#Gᶜ.edgeFinset : ℤ) := by
  rw [← edgesTwice]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · subst e; simp [c, d, a]
  · by_cases A : G.Adj x y <;> simp [c, d, a, e, Ne.symm e, A]

/-- **Missing-edge lemma in Mathlib's language.** If `G` has no induced four-cycle and
`h` is the number of vertices minus the clique number, then `h (h + 2)` is at most
four times the number of edges of the complement. -/
theorem missingEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G) :
    (Fintype.card V - G.cliqueNum) * (Fintype.card V - G.cliqueNum + 2) ≤
      4 * #Gᶜ.edgeFinset := by
  have le := G.cliqueNum_le_natCard
  rw [Nat.card_eq_fintype_card] at le
  have h := deficit (R := G.Adj) (s := univ) (w := (G.cliqueNum : ℤ))
    (fun x => G.loopless.irrefl x) (fun _ _ h => h.symm) (freeOf free univ) (maxOf G).2
    (by unfold size; rw [card_univ]; exact_mod_cast le)
  rw [missDouble] at h
  unfold size at h
  rw [card_univ] at h
  zify [le]
  linarith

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

theorem baseForm (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V) :
    triangleDensity G ≤ ceiling G ↔
      0 ≤ OAMD.Join.E (Fintype.card V : ℤ) (Fintype.card V - G.cliqueNum) #Gᶜ.edgeFinset -
        OAMD.Join.D (Fintype.card V : ℤ) (Fintype.card V - G.cliqueNum) *
          excess G.Adj univ := by
  rw [← (slackOf G three).1, (densityForm G.Adj univ _ (by simpa [size] using three)).1,
    normalize (missDouble G)]
  simp only [size, card_univ]

/-- **General form.** Let `G` be any graph on at least three vertices that is not complete
and has `(n - ω)² ≤ 4m`, where `m` counts missing edges. If `G` satisfies the bound, then
its join with any nonempty complete graph satisfies it strictly. -/
theorem strictJoins (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (many : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset)
    (bound : triangleDensity G ≤ ceiling G) (r : ℕ) :
    triangleDensity (join G (Fin (r+1))) < ceiling (join G (Fin (r+1))) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  zify [hd.le] at many
  have z := OAMD.Join.climb (by exact_mod_cast three) (by omega) (by omega) many
    ((baseForm G three).mp bound) r
  have next := OAMD.Join.strictStep (n := (Fintype.card V : ℤ) + r) (by omega) (by omega)
    (by omega) many z
  refine (joinForm G three (r+1)).2.mpr ?_
  push_cast
  rw [← add_assoc]
  exact next

/-- **Characterisation.** Let `G` be any graph on at least three vertices that is not complete
(induced four-cycles are allowed). All joins of `G` with complete graphs satisfy the
bound if and only if `G` satisfies it and `(n - ω)² ≤ 4m`, where `m` counts missing edges. -/
theorem allJoins (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) :
    (∀ r : ℕ, triangleDensity (join G (Fin r)) ≤ ceiling (join G (Fin r))) ↔
    triangleDensity G ≤ ceiling G ∧
      (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  have sq : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset ↔
      ((Fintype.card V : ℤ) - G.cliqueNum) ^ 2 ≤ 4 * (#Gᶜ.edgeFinset : ℤ) := by
    zify [hd.le]
  have base := baseForm G three
  rw [sq, base]
  constructor
  · intro all
    refine ⟨by simpa using (joinForm G three 0).1.mp (all 0), ?_⟩
    by_contra bad
    let h : ℤ := (Fintype.card V : ℤ) - G.cliqueNum
    have h1 : 1 ≤ h := by omega
    let r : ℕ := (h^2*(h+2)).toNat
    have rr : (r : ℤ) = h^2*(h+2) := Int.toNat_of_nonneg (by positivity)
    have rp : 0 ≤ (r : ℤ) := Int.natCast_nonneg _
    have neg := OAMD.Join.eventuallyNegative (n := (Fintype.card V : ℤ) + r) (h := h)
      (m := #Gᶜ.edgeFinset) h1 (by omega) (by omega) (not_le.mp bad) (by omega)
    have ps := OAMD.Join.positiveD (n := (Fintype.card V : ℤ) + r) h1 (by omega)
    have ex := excessNonneg (R := G.Adj) (fun x => G.loopless.irrefl x)
      (fun _ _ h => h.symm) univ
    have now := (joinForm G three r).1.mp (all r)
    linarith [mul_nonneg ps.le ex]
  · rintro ⟨b, g⟩ r
    exact (joinForm G three r).1.mpr
      (OAMD.Join.climb (by exact_mod_cast three) (by omega) (by omega) g b r)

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

/-- **Explicit threshold.** Let `G` be any graph on at least three vertices that is not
complete and has `(n - ω)² ≤ 4m`. Write `b = T + m (n - 2) - C(n,3)` with `T` the number of
triangles. Once `6 b ≤ (4m - (n - ω)²) (n + r - 2)`, the join of `G` with `r` universal
vertices satisfies the bound strictly, whether or not `G` does. -/
theorem threshold (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (many : (Fintype.card V - G.cliqueNum) ^ 2 ≤ 4 * #Gᶜ.edgeFinset) (r : ℕ)
    (large : 6 * ((#(G.cliqueFinset 3) : ℤ) + #Gᶜ.edgeFinset * (Fintype.card V - 2) -
        (Fintype.card V).choose 3) ≤
      (4 * #Gᶜ.edgeFinset - ((Fintype.card V : ℤ) - G.cliqueNum) ^ 2) *
        (Fintype.card V + r - 2)) :
    triangleDensity (join G (Fin r)) < ceiling (join G (Fin r)) := by
  have hd := deficitPos ne
  have cp := cliquePos G three
  zify [hd.le] at many
  rw [← excessCount G three] at large
  exact (joinForm G three r).2.mpr
    (OAMD.Join.enough (by omega) (by omega) (by omega) many large)

/-- **Explicit form for graphs without induced four-cycles.** With `b` as in `threshold`, the
join with `r` universal vertices satisfies the bound strictly once `3 b ≤ (n - ω) (n + r - 2)`. -/
theorem explicit (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G) (r : ℕ)
    (large : 3 * ((#(G.cliqueFinset 3) : ℤ) + #Gᶜ.edgeFinset * (Fintype.card V - 2) -
        (Fintype.card V).choose 3) ≤
      ((Fintype.card V : ℤ) - G.cliqueNum) * (Fintype.card V + r - 2)) :
    triangleDensity (join G (Fin r)) < ceiling (join G (Fin r)) := by
  have hd := deficitPos ne
  have g := missingEdges G free
  refine threshold G three ne (by nlinarith) r ?_
  zify [hd.le] at g
  have size : (0 : ℤ) ≤ (Fintype.card V : ℤ) + r - 2 := by omega
  have two : 2 * ((Fintype.card V : ℤ) - G.cliqueNum) ≤
      4 * (#Gᶜ.edgeFinset : ℤ) - ((Fintype.card V : ℤ) - G.cliqueNum) ^ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_right two size]

/-- **Every noncomplete graph without induced four-cycles obeys the bound strictly after
enough universal vertices**, whether or not it did so at the start. -/
theorem eventually (G : SimpleGraph V) [DecidableRel G.Adj] (three : 3 ≤ Fintype.card V)
    (ne : G ≠ ⊤) (free : ¬ (SimpleGraph.cycleGraph 4).IsIndContained G) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, triangleDensity (join G (Fin r)) < ceiling (join G (Fin r)) := by
  have hd := deficitPos ne
  have g := missingEdges G free
  refine ⟨(excess G.Adj univ).toNat, fun r hr => threshold G three ne (by nlinarith) r ?_⟩
  zify [hd.le] at g
  have ex := excessNonneg (R := G.Adj) (fun x => G.loopless.irrefl x)
    (fun _ _ h => h.symm) univ
  rw [← excessCount G three]
  have rr : excess G.Adj univ ≤ r := by omega
  have one : 1 ≤ 4*(#Gᶜ.edgeFinset : ℤ) - ((Fintype.card V : ℤ) - G.cliqueNum)^2 := by nlinarith
  have w : excess G.Adj univ ≤ (Fintype.card V : ℤ) + r - 2 := by omega
  nlinarith

end OAMD.Simple
