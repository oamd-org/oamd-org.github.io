import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Laplacian energy of a tree from a connected core

`T` is a tree on `Fin n`, and `C` is a nonempty connected set of vertices such that every vertex is
within distance two of `C`. If `L i` are the Laplacian eigenvalues and `d` is their mean, then
`H = (∑ i, |L i - d|)/2` is half the Laplacian energy.

* `laplacianBasis`: every finite graph Laplacian has an orthonormal eigenbasis.
* `coreBound`: the two lower bounds for `H`, for every orthonormal eigenbasis.
* `weakBound`: the reduced bound without its additive term, for every order.
* `leafBound`: the form in terms of leaves, for a core without leaves.
* `diameterBound`: the leaf form for every tree of diameter at least four, with no core in the statement.
* `sharpTree`, `sharpLeading`: the additive term and the leading constant cannot be raised.

Eigenvectors are the rows `V i` of a square array. `ortho V` says that the rows are orthonormal.
-/

namespace OAMD.CoreEnergy
noncomputable section
open Finset

variable {N J k n : ℕ}

/-! ### Notation -/

-- The positive root of r² + r = 1. Its value is `phi` below.
def golden (r : ℝ) := 0 < r ∧ r^2+r=1

def dot (x y : Fin N → ℝ) := ∑ a, x a*y a

def combine (u : Fin J → Fin N → ℝ) (c : Fin J → ℝ) (a : Fin N) :=
  ∑ j, c j*u j a

def ortho (u : Fin J → Fin N → ℝ) : Prop :=
  ∀ j k, dot (u j) (u k) = if j=k then 1 else 0

private theorem flip (x y : Fin N → ℝ) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem expand (u : Fin J → Fin N → ℝ) (c : Fin J → ℝ) (v : Fin N → ℝ) :
    dot (combine u c) v = ∑ j, c j * dot (u j) v := by
  simp only [dot,combine,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-! ### The Laplacian of a subdivided star in coordinates -/

abbrev Arm (k : ℕ) := Fin (k+1) → ℝ

abbrev Values (k : ℕ) := ℝ × Arm k × Arm k

abbrev Modes (k : ℕ) := ℝ × (ℝ × ℝ) × (Fin k → ℝ × ℝ)

def total (x : Arm k) := ∑ i, x i

def diff (x : Arm k) (i : Fin k) := x i.succ - x 0

def lap (w : Values k) : Values k :=
  (((k:ℝ)+1)*w.1 - total w.2.1,
   fun i => 2*w.2.1 i - w.1 - w.2.2 i,
   fun i => w.2.2 i - w.2.1 i)

def mix (a b x y : ℝ) := (a*x+y,b*x+y)

def coords (a b r : ℝ) (w : Values k) : Modes k :=
  let X := total w.2.1
  let Y := total w.2.2
  (w.1+X+Y, mix a b (((k:ℝ)+1)*w.1-X) (X-Y),
    fun i => mix (-1-r) r (diff w.2.1 i) (diff w.2.2 i))

def diag (a b r : ℝ) (z : Modes k) : Modes k :=
  (0, ((2-a)*z.2.1.1,(2-b)*z.2.1.2),
   fun i => ((2+r)*(z.2.2 i).1,(1-r)*(z.2.2 i).2))

private theorem distinctMix {a b x y u v : ℝ} (h : a ≠ b)
    (e : mix a b x y = mix a b u v) : x = u ∧ y = v := by
  simp only [mix, Prod.mk.injEq] at e
  have f : (a-b)*(x-u) = 0 := by linarith [e.1,e.2]
  have g := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr h))
  exact ⟨g, by rw [g] at e; linarith [e.1]⟩

private theorem solveMix {a b : ℝ} (h : a ≠ b) (z : ℝ × ℝ) :
    ∃ p : ℝ × ℝ, mix a b p.1 p.2 = z := by
  let x := (z.1-z.2)/(a-b)
  have f : x*(a-b) = z.1-z.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨(x,z.1-a*x), Prod.ext ?_ ?_⟩ <;> simp only [mix] <;> linarith

private theorem sumDiff (x : Arm k) :
    total x = ((k:ℝ)+1)*x 0 + ∑ i, diff x i := by
  simp only [total, Fin.sum_univ_succ, diff, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem armExists (X : ℝ) (d : Fin k → ℝ) :
    ∃ x : Arm k, total x = X ∧ diff x = d := by
  let t := (X - ∑ i, d i)/((k:ℝ)+1)
  let x : Arm k := Fin.cons t (fun i => d i+t)
  have hd : diff x = d := by funext i; simp [diff,x]
  refine ⟨x, ?_, hd⟩
  rw [sumDiff,hd,show x 0 = t by simp [x]]
  unfold t
  rw [mul_div_cancel₀ _ (show (k:ℝ)+1 ≠ 0 by positivity)]
  ring

private theorem armUnique (x y : Arm k) (s : total x = total y) (h : diff x = diff y) :
    x = y := by
  rw [sumDiff,sumDiff,h] at s
  have t := mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity) (add_right_cancel s)
  funext i
  refine Fin.cases t (fun j => ?_) i
  have z := congrFun h j
  unfold diff at z
  rw [t] at z
  exact sub_left_inj.mp z

theorem starInjective {a b r : ℝ} (hab : a ≠ b) (hr : golden r) :
    Function.Injective (coords (k:=k) a b r) := by
  rintro ⟨c,x,y⟩ ⟨d,u,v⟩ e
  simp only [coords,Prod.mk.injEq] at e
  obtain ⟨f,g⟩ := distinctMix hab e.2.1
  have cd : c = d := by
    have z : (2*((k:ℝ)+1)+1)*(c-d) = 0 := by linarith [e.1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))
  rw [cd] at f
  have de (i : Fin k) := distinctMix (show -1-r ≠ r by linarith [hr.1]) (congrFun e.2.2 i)
  exact Prod.ext cd (Prod.ext (armUnique x u (by linarith) (funext fun i => (de i).1))
    (armUnique y v (by linarith) (funext fun i => (de i).2)))

theorem starSurjective {a b r : ℝ} (hab : a ≠ b) (hr : golden r) :
    Function.Surjective (coords (k:=k) a b r) := by
  rintro ⟨s,z,w⟩
  obtain ⟨⟨p,q⟩,hp⟩ := solveMix hab z
  let m := (k:ℝ)+1
  let c := (s+2*p+q)/(2*m+1)
  have hc : c*(2*m+1) = s+2*p+q := div_mul_cancel₀ _ (by unfold m; positivity)
  choose d hd using fun i => solveMix (show -1-r ≠ r by linarith [hr.1]) (w i)
  obtain ⟨x,hx,dx⟩ := armExists (m*c-p) (fun i => (d i).1)
  obtain ⟨y,hy,dy⟩ := armExists (m*c-p-q) (fun i => (d i).2)
  refine ⟨(c,x,y),?_⟩
  simp only [coords,hx,hy,dx,dy,Prod.mk.injEq]
  refine ⟨by linarith, ?_, funext hd⟩
  change mix a b (m*c-(m*c-p)) (m*c-p-(m*c-p-q)) = z
  rw [sub_sub_cancel,sub_sub_cancel]
  exact hp

theorem starLinear (a b r s : ℝ) (w z : Values k) :
    coords a b r (s • w + z) = s • coords a b r w + coords a b r z := by
  simp only [coords,total,diff,mix,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (funext fun i => Prod.ext ?_ ?_)) <;>
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul] <;> ring

def slope (m a : ℝ) := a^2 + (m-1)*a = 1

private theorem meanBlock {m a : ℝ} (ha : slope m a) (p q : ℝ) :
    a*((m+1)*p-q)+(-p+2*q) = (2-a)*(a*p+q) := by
  unfold slope at ha
  linarith only [congrArg (fun t => t*p) ha]

private theorem diffBlock {a : ℝ} (ha : slope 2 a) (p q : ℝ) :
    a*(2*p-q)+(q-p) = (1-a)*(a*p+q) := by
  unfold slope at ha
  linarith only [congrArg (fun t => t*p) ha]

theorem starDiagonal {a b r : ℝ} (ha : slope ((k:ℝ)+1) a)
    (hb : slope ((k:ℝ)+1) b) (hr : golden r) (w : Values k) :
    coords a b r (lap w) = diag a b r (coords a b r w) := by
  rcases w with ⟨c,x,y⟩
  let m := (k:ℝ)+1
  have hx : total (lap (k:=k) (c,x,y)).2.1 = 2*total x-m*c-total y := by
    simp only [lap,total,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,m]
  have hy : total (lap (k:=k) (c,x,y)).2.2 = total y-total x := by
    simp only [lap,total,Finset.sum_sub_distrib]
  let p := m*c-total x
  let q := total x-total y
  have h (t : ℝ) (ht : slope m t) :
      t*(m*p-(2*total x-m*c-total y)) +
        (2*total x-m*c-total y-(total y-total x)) = (2-t)*(t*p+q) := by
    rw [← meanBlock ht]
    unfold p q
    ring
  simp only [coords,hx,hy,diag,Prod.mk.injEq,mix]
  refine ⟨?_,⟨h a ha,h b hb⟩,?_⟩
  · simp only [lap,m]
    ring
  · funext i
    have f (t : ℝ) (ht : slope 2 t) :
        t * diff (lap (k:=k) (c,x,y)).2.1 i + diff (lap (k:=k) (c,x,y)).2.2 i =
          (1-t)*(t*diff x i+diff y i) := by
      rw [← diffBlock ht]
      simp only [diff,lap]
      ring
    have g := f (-1-r) (by unfold slope; linarith [hr.2])
    rw [show 1-(-1-r)=2+r by ring] at g
    exact Prod.ext g (f r (by unfold slope; linarith [hr.2]))

def residual (a b : ℝ) : Fin 3 → ℝ := ![0, 2-a, 2-b]

def phi : ℝ := (Real.sqrt 5-1)/2

theorem goldenPhi : golden phi := by
  unfold golden phi
  have h : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by positivity)
  constructor
  · nlinarith [Real.sqrt_nonneg 5]
  · linarith

/-! ### Edge sums and layers -/

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def form (E : Edges N) (x : Fin N → ℝ) :=
  ∑ e ∈ E, (x e.1-x e.2)^2

def diagonal (E : Edges N) (d : ℝ) (mu : Fin N → ℝ) (v : Fin N → Fin N → ℝ) :=
  ortho v ∧ ∀ x, form E x - d * dot x x = ∑ i, mu i * dot x (v i)^2

def unitAt (i j : Fin N) : ℝ := if j=i then 1 else 0

theorem unitDot (i : Fin N) (x : Fin N → ℝ) : dot (unitAt i) x = x i := by
  simp [unitAt,dot]

def inside (C : Finset (Fin N)) (E : Edges N) :=
  E.filter (fun e => e.1 ∈ C ∧ e.2 ∈ C)

def pick (S : Finset (Fin N)) (p : Fin N → Fin N) : Edges N :=
  S.image (fun i => (i,p i))

def armVec (i : Fin N) (F : Finset (Fin N)) (w : ℝ) (j : Fin N) : ℝ :=
  if j=i then w else if j ∈ F then -1 else 0

theorem armNorm {i : Fin N} {F : Finset (Fin N)} (hi : i ∉ F) (w : ℝ) :
    dot (armVec i F w) (armVec i F w) = w^2+F.card := by
  have h (j : Fin N) : armVec i F w j * armVec i F w j =
      (if j=i then w^2 else 0) + (if j ∈ F then 1 else 0) := by
    by_cases he : j=i
    · subst j; simp [armVec,hi,sq]
    · by_cases hj : j ∈ F <;> simp [armVec,he,hj]
  unfold dot
  simp_rw [h]
  simp [sum_add_distrib]

structure NearCore (E : Edges N) (C A B : Finset (Fin N)) : Prop where
  noLoops : ∀ e ∈ E, e.1 ≠ e.2
  core : C.card ≤ (inside C E).card + 1
  ca : Disjoint C A
  cb : Disjoint C B
  ab : Disjoint A B
  cover : C ∪ A ∪ B = univ
  attach : ∀ a ∈ A, ∃ c ∈ C, (a,c) ∈ E
  extend : ∀ b ∈ B, ∃ a ∈ A, (b,a) ∈ E

theorem rangePhi : 0 ≤ phi ∧ phi ≤ 2 / 3 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold phi
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

-- Adding up the deficits below the mean, given the two counts of small eigenvalues.
theorem deficit {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ)
    (i₀ : Fin n) (hz : u i₀ = 0) (S T : Finset (Fin n))
    (hst : S ⊆ T) (hs : ∀ i ∈ S, u i ≤ 1-phi) (ht : ∀ i ∈ T, u i ≤ 1) :
    let d : ℝ := 2 - 2 / n
    let H := ∑ i, max 0 (d - u i)
    (T.card : ℝ) * (d - 1) + phi * S.card + (1-phi) ≤ H ∧
    (6 ≤ n → ((1+phi)/2 - 1/(n:ℝ)) * (T.card + (S.card : ℝ)) + (1-phi) ≤ H) := by
  intro d H
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd : 1 ≤ d := by
    unfold d
    have : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
    linarith
  have hr := rangePhi
  have point (i : Fin n) :
      (if i ∈ T then d-1 else 0) + (if i ∈ S then phi else 0) +
      (if i = i₀ then 1-phi else 0) ≤ max 0 (d - u i) := by
    have left := le_max_left (0:ℝ) (d - u i)
    have right := le_max_right (0:ℝ) (d - u i)
    by_cases hi : i = i₀
    · subst i
      rw [hz, ite_eq_left rfl]
      apply le_trans _ (le_max_right _ _)
      split_ifs <;> linarith
    rw [ite_eq_right hi, add_zero]
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ite_eq_left (hst h)]
      linarith [hs i h]
    rw [ite_eq_right h, add_zero]
    split
    · rename_i h'
      linarith [ht i h']
    · exact left
  have h := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp [sum_add_distrib] at h
  constructor
  · unfold H
    linarith
  · intro h6
    have h6' : (6:ℝ) ≤ n := by exact_mod_cast h6
    have hd : 5/3 ≤ d := by
      unfold d
      have : 2/(n:ℝ) ≤ 1/3 := (div_le_iff₀ hn0).mpr (by linarith)
      linarith
    have hc : (S.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hst
    have hmul := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ d - 1 - phi by linarith)
    unfold H
    have hid : (1+phi)/2 - 1/(n:ℝ) = (d-1+phi)/2 := by unfold d; ring
    rw [hid]
    linarith

-- For the star with m arms this is 2 minus the smaller root of z² - (m+3)z + 2m+1.
def gap (m : ℝ) := (Real.sqrt ((m-1)^2+4) - (m-1))/2

theorem gapBounds (m : ℝ) (hm : 3 ≤ m) :
    2/(2*m+1) < gap m ∧ gap m < 1/(m-1) := by
  have sq := Real.sq_sqrt (show 0 ≤ (m-1)^2+4 by positivity)
  have poly : (gap m)^2 + (m-1)*gap m = 1 := by unfold gap; nlinarith
  have hx : 0 < gap m := by
    unfold gap
    nlinarith [Real.sqrt_nonneg ((m-1)^2+4)]
  have hm1 : 0 < m-1 := by linarith
  have htop : gap m < 1/(m-1) := (lt_div_iff₀ hm1).mpr (by nlinarith)
  refine ⟨(div_lt_iff₀ (by linarith : 0 < 2*m+1)).mpr ?_, htop⟩
  have hu : gap m < 1 := htop.trans_le ((div_le_iff₀ hm1).mpr (by linarith))
  nlinarith [mul_pos hx (sub_pos.mpr hu)]

def excess (m : ℝ) :=
  let d := 2 - 2/(2*m+1)
  d + (m-1)*(d-(1-phi)) + (d-(2-gap m)) - m*(d-(1-phi))

theorem finiteWitness (ε : ℝ) (he : 0 < ε) (M : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ M < m ∧ 1-phi < excess m ∧ excess m < 1-phi+ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (3:ℝ) M) (1+1/ε))
  have hm3 : (3:ℝ) ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm.le
  have hM : (M:ℝ) < m := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
  have h1 : 1+1/ε < (m:ℝ) := (le_max_right _ _).trans_lt hm
  have hp : 0 < (m:ℝ)-1 := by linarith
  have h2 := (div_lt_iff₀ he).mp (show 1/ε < (m:ℝ)-1 by linarith)
  have h3 : 1/((m:ℝ)-1) < ε := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨hl, hu⟩ := gapBounds m hm3
  have h4 : 0 < 2/(2*(m:ℝ)+1) := by positivity
  refine ⟨m, by exact_mod_cast hm3, by exact_mod_cast hM, ?_, ?_⟩ <;> unfold excess <;> dsimp only <;> linarith

theorem energy {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ)
    (tr : ∑ i, (2 - 2/(n:ℝ) - u i) = 0)
    (i₀ : Fin n) (hz : u i₀ = 0) (S T : Finset (Fin n))
    (hst : S ⊆ T) (hs : ∀ i ∈ S, u i ≤ 1-phi) (ht : ∀ i ∈ T, u i ≤ 1) :
    let d : ℝ := 2 - 2 / n
    let H := (∑ i, |u i - d|)/2
    (T.card : ℝ) * (d - 1) + phi * S.card + (1-phi) ≤ H ∧
    (6 ≤ n → ((1+phi)/2 - 1/(n:ℝ)) * (T.card + (S.card : ℝ)) + (1-phi) ≤ H) := by
  intro d H
  have pt (i : Fin n) : 2 * max 0 (d - u i) = |u i - d| + (d - u i) := by
    rcases le_total (u i) d with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => pt i)
  change ∑ i, (d - u i) = 0 at tr
  rw [← mul_sum,sum_add_distrib,tr,add_zero] at hh
  have hid : H = ∑ i, max 0 (d - u i) := by unfold H; linarith
  rw [hid]
  exact deficit hn u i₀ hz S T hst hs ht

-- The coordinate Laplacian of the star, its diagonal form, and the resulting upper bound.
theorem sharpStar (ε : ℝ) (he : 0 < ε) (M : ℕ) :
    ∃ (k : ℕ) (a b : ℝ), 3 ≤ k+1 ∧ M ≤ k ∧
      Function.Bijective (coords (k:=k) a b phi) ∧
      (∀ w : Values k, coords a b phi (lap w) = diag a b phi (coords a b phi w)) ∧
      let m := (k:ℝ)+1
      let d := (2:ℝ)-2/(2*m+1)
      let H := ((k:ℝ)*(|(2+phi)-d|+|(1-phi)-d|) + ∑ i, |residual a b i-d|)/2
      H < m*(d-1)+phi*m+(1-phi)+ε ∧ H < ((1+phi)/2-1/(2*m+1))*(2*m)+(1-phi)+ε := by
  obtain ⟨n,hn,hM,_,hu⟩ := finiteWitness ε he M
  cases n with
  | zero => omega
  | succ k =>
    let m := (k:ℝ)+1
    have hm : 3 ≤ m := by unfold m; exact_mod_cast hn
    let a := gap m
    let b := 1-m-a
    have ha : slope m a := by
      have sq := Real.sq_sqrt (show 0 ≤ (m-1)^2+4 by positivity)
      unfold slope a gap
      nlinarith
    have hb : slope m b := by unfold slope b; unfold slope at ha; linarith
    have hp : 0 < 2/(2*m+1) := by positivity
    have hlow : 2/(2*m+1) < a := (gapBounds m hm).1
    have hab : a ≠ b := by unfold b; linarith
    refine ⟨k,a,b,hn,by omega,⟨starInjective hab goldenPhi,starSurjective hab goldenPhi⟩,
      starDiagonal ha hb goldenPhi,?_⟩
    intro m' d H
    have dd : d = 2 - 2/(2*m+1) := rfl
    have hd : 1 < d := by
      have : 2/(2*m+1) < 1 := (div_lt_iff₀ (by linarith : 0 < 2*m+1)).mpr (by linarith)
      linarith
    have hr := rangePhi.1
    have hb0 : b < 0 := by unfold b; linarith
    have hi : H = m*(d-1) + phi*m + excess m := by
      unfold H
      simp only [Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      change ((k:ℝ)*(|(2+phi)-d|+|(1-phi)-d|)+(|0-d|+(|2-a-d|+|2-b-d|)))/2 = _
      rw [abs_of_pos (show 0 < 2+phi-d by linarith),abs_of_neg (show 1-phi-d < 0 by linarith),
        abs_of_neg (show 0-d < 0 by linarith),abs_of_neg (show 2-a-d < 0 by linarith),
        abs_of_pos (show 0 < 2-b-d by linarith)]
      have hk : (k:ℝ) = m-1 := by unfold m; ring
      have mul : (2*m+1)*(2/(2*m+1)) = 2 := by field_simp
      rw [hk,dd]
      unfold excess b a
      dsimp only
      linarith only [mul]
    rw [Nat.cast_succ] at hu
    change excess m < 1-phi+ε at hu
    have id : ((1+phi)/2-1/(2*m+1))*(2*m) = m*(d-1)+phi*m := by rw [dd]; ring
    change H < m*(d-1)+phi*m+(1-phi)+ε ∧ H < ((1+phi)/2-1/(2*m+1))*(2*m)+(1-phi)+ε
    rw [id]
    constructor <;> linarith

/-! ### Counting small eigenvalues with test functions -/

theorem orderedCutoff {n q : ℕ} (u : Fin n → ℝ) (b : ℝ)
    (hu : Monotone u) (T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hi : Function.Injective T)
    (ht : ∀ x, (∑ j, (u j - b) * (T x j)^2) ≤ 0) :
    ∀ i : Fin n, i.val < q → u i ≤ b := by
  intro i hq
  by_contra hle
  have hbi : b < u i := lt_of_not_ge hle
  let L : (Fin q → ℝ) →ₗ[ℝ] (Fin i.val → ℝ) :=
    { toFun := fun x j => T x ⟨j.val, j.isLt.trans i.isLt⟩
      map_add' := by
        intro x y
        ext j
        simp
      map_smul' := by
        intro c x
        ext j
        simp }
  have hnotinj : ¬ Function.Injective L := by
    intro hLinj
    have hrank := LinearMap.finrank_le_finrank_of_injective hLinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hrank
    have hqle : q ≤ i.val := by
      simpa using hrank
    exact (not_lt_of_ge hqle) hq
  have hinj : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hTx : T x = 0 := by
      funext k
      by_contra hk
      have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (u j - b) * (T x j)^2 := by
        intro j _
        by_cases hj : j.val < i.val
        · have hzero : T x j = 0 := by
            have hx' := congrFun hx ⟨j.val, hj⟩
            simpa [L] using hx'
          simp [hzero]
        · have hle_ji : i ≤ j := Fin.le_def.mpr (le_of_not_gt hj)
          have hle_u : u i ≤ u j := hu hle_ji
          have hbuj : b ≤ u j := le_trans (le_of_lt hbi) hle_u
          exact mul_nonneg (sub_nonneg.mpr hbuj) (sq_nonneg (T x j))
      have hex : ∃ j ∈ (Finset.univ : Finset (Fin n)),
          0 < (u j - b) * (T x j)^2 := by
        by_cases hklt : k.val < i.val
        · have hzero : T x k = 0 := by
            have hx' := congrFun hx ⟨k.val, hklt⟩
            simpa [L] using hx'
          exact False.elim (hk hzero)
        · have hle_ik : i ≤ k := Fin.le_def.mpr (le_of_not_gt hklt)
          have hle_u : u i ≤ u k := hu hle_ik
          have hb : 0 < u k - b := sub_pos.mpr (lt_of_lt_of_le hbi hle_u)
          have hsq : 0 < (T x k)^2 := sq_pos_of_ne_zero hk
          exact ⟨k, Finset.mem_univ k, mul_pos hb hsq⟩
      have hpos : 0 < ∑ j, (u j - b) * (T x j)^2 :=
        Finset.sum_pos' hterm_nonneg hex
      exact not_lt_of_ge (ht x) hpos
    have hx0 : x = 0 := hi (by simpa using hTx)
    exact hx0
  exact hnotinj hinj

theorem prefixEnergyControl {n t k p : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : p+k+t = n) (hkp : k ≤ p)
    (u : Fin n → ℝ) (hu : Monotone u)
    (tr : ∑ i, (2 - 2/(n:ℝ) - u i) = 0)
    (zero : Fin n) (hz : u zero = 0)
    (A : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (ha : Function.Injective A)
    (B : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hb : Function.Injective B)
    (lo : ∀ x, (∑ j, (u j - (1-(Real.sqrt 5-1)/2)) * (A x j)^2) ≤ 0)
    (hi : ∀ y, (∑ j, (u j - 1) * (B y j)^2) ≤ 0) :
    let d := 2 - 2/(n:ℝ)
    let r := (Real.sqrt 5-1)/2
    let H := (∑ j, |u j - d|)/2
    (p:ℝ)*(d-1) + r*k + (1-r) ≤ H ∧
      (6 ≤ n → ((1+r)/2 - 1/(n:ℝ))*((n:ℝ)-t) + (1-r) ≤ H) := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨p, by omega⟩
  have sub : Iio a ⊆ Iio b := by
    intro i hi'
    exact mem_Iio.mpr (lt_of_lt_of_le (mem_Iio.mp hi') (Fin.le_def.mpr hkp))
  have caps := energy hn u tr zero hz (Iio a) (Iio b) sub
    (fun i h => orderedCutoff u _ hu A ha lo i (show i < a from mem_Iio.mp h))
    (fun i h => orderedCutoff u _ hu B hb hi i (show i < b from mem_Iio.mp h))
  have count : (p:ℝ) + k = (n:ℝ) - t := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hsize
  rw [Fin.card_Iio, Fin.card_Iio] at caps
  rw [← count]
  exact caps

theorem disjointGradients {n m q : ℕ} (u : Fin n → ℝ) (b : ℝ)
    (F : Fin q → Fin n → ℝ) (D : Fin q → Fin m → ℝ)
    (T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (vf : ∀ i j, i ≠ j → ∀ v, F i v * F j v = 0)
    (ed : ∀ i j, i ≠ j → ∀ e, D i e * D j e = 0)
    (pos : ∀ i, 0 < ∑ v, (F i v)^2)
    (cap : ∀ i, (∑ e, (D i e)^2) ≤ b * ∑ v, (F i v)^2)
    (mass : ∀ x, (∑ j, (T x j)^2) = ∑ v, (∑ i, x i * F i v)^2)
    (energy : ∀ x, (∑ j, u j * (T x j)^2) = ∑ e, (∑ i, x i * D i e)^2) :
    Function.Injective T ∧ ∀ x, (∑ j, (u j - b) * (T x j)^2) ≤ 0 := by
  have expandSquares (d : ℕ) (A : Fin q → Fin d → ℝ)
      (h : ∀ i j, i ≠ j → ∀ v, A i v * A j v = 0) (x : Fin q → ℝ) :
      (∑ v, (∑ i, x i * A i v)^2) =
        ∑ i, (x i)^2 * ∑ v, (A i v)^2 := by
    calc
      (∑ v, (∑ i, x i * A i v)^2)
          = ∑ v, ∑ i, (x i)^2 * (A i v)^2 := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [pow_two, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            rw [Finset.sum_eq_single i]
            · ring
            · intro j hj hji
              have hzero : A i v * A j v = 0 := h i j (Ne.symm hji) v
              calc
                (x i * A i v) * (x j * A j v)
                    = (x i * x j) * (A i v * A j v) := by ring
                _ = 0 := by rw [hzero, mul_zero]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
      _ = ∑ i, ∑ v, (x i)^2 * (A i v)^2 := by
            rw [Finset.sum_comm]
      _ = ∑ i, (x i)^2 * ∑ v, (A i v)^2 := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [Finset.mul_sum]
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    ext i
    by_contra hxi
    have hsumpos : 0 < ∑ v, (∑ j, x j * F j v)^2 := by
      rw [expandSquares n F vf x]
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (sq_nonneg (x j))
          (Finset.sum_nonneg (fun v _ => sq_nonneg (F j v)))
      · exact ⟨i, Finset.mem_univ i,
          mul_pos (sq_pos_of_ne_zero hxi) (pos i)⟩
    have hsumzero : (∑ v, (∑ j, x j * F j v)^2) = 0 := by
      rw [← mass x]
      simp [hx]
    exact (ne_of_gt hsumpos) hsumzero
  refine ⟨hinj, ?_⟩
  intro x
  have hsplit :
      (∑ j, (u j - b) * (T x j)^2)
        = (∑ j, u j * (T x j)^2) - b * ∑ j, (T x j)^2 := by
    have h1 : (∑ j, (u j - b) * (T x j)^2)
        = ∑ j, (u j * (T x j)^2 - b * (T x j)^2) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [sub_mul]
    rw [h1, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
  have hbound :
      (∑ j, u j * (T x j)^2) ≤ b * ∑ j, (T x j)^2 := by
    rw [energy x]
    rw [mass x]
    rw [expandSquares m D ed x]
    rw [expandSquares n F vf x]
    have hstep :
        (∑ i, (x i)^2 * ∑ e, (D i e)^2)
          ≤ ∑ i, b * ((x i)^2 * ∑ v, (F i v)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        (x i)^2 * ∑ e, (D i e)^2
            ≤ (x i)^2 * (b * ∑ v, (F i v)^2) :=
                mul_le_mul_of_nonneg_left (cap i) (sq_nonneg (x i))
        _ = b * ((x i)^2 * ∑ v, (F i v)^2) := by ring
    have hdist :
        b * (∑ i, (x i)^2 * ∑ v, (F i v)^2)
          = ∑ i, b * ((x i)^2 * ∑ v, (F i v)^2) := by
      simp only [Finset.mul_sum]
    rw [hdist]
    exact hstep
  rw [hsplit]
  apply sub_nonpos.mpr
  exact hbound

def EdgeTests {n m q : ℕ} (l r : Fin m → Fin n) (u : Fin n → ℝ) (b : ℝ)
    (F : Fin q → Fin n → ℝ) (T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  (∀ i j, i ≠ j → ∀ v, F i v * F j v = 0) ∧
  (∀ i j, i ≠ j → ∀ e, F i (l e) * F j (r e) = 0) ∧
  (∀ i, 0 < ∑ v, (F i v)^2) ∧
  (∀ i, (∑ e, (F i (l e) - F i (r e))^2) ≤ b * ∑ v, (F i v)^2) ∧
  (∀ x, (∑ j, (T x j)^2) = ∑ v, (∑ i, x i * F i v)^2) ∧
  (∀ x, (∑ j, u j * (T x j)^2) = ∑ e, (∑ i, x i * (F i (l e) - F i (r e)))^2)

theorem edgeEnergyControl {n m t k p : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : p+k+t = n) (hkp : k ≤ p)
    (l r : Fin m → Fin n) (u : Fin n → ℝ) (hu : Monotone u)
    (tr : ∑ i, (2 - 2/(n:ℝ) - u i) = 0)
    (zero : Fin n) (hz : u zero = 0)
    (F : Fin k → Fin n → ℝ) (G : Fin p → Fin n → ℝ)
    (A : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (low : EdgeTests l r u (1-(Real.sqrt 5-1)/2) F A)
    (unit : EdgeTests l r u 1 G B) :
    let d := 2 - 2/(n:ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ j, |u j - d|)/2
    (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
      (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-t) + (1-ρ) ≤ H) := by
  have applyTests {q : ℕ} {b : ℝ} {X : Fin q → Fin n → ℝ}
      {T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (tests : EdgeTests l r u b X T) :
      Function.Injective T ∧ ∀ x, (∑ j, (u j - b) * (T x j)^2) ≤ 0 := by
    obtain ⟨vert, across, pos, cost, mass, form⟩ := tests
    refine disjointGradients u b X (fun i e => X i (l e) - X i (r e))
      T vert ?_ pos cost mass form
    intro i j h e
    rw [sub_mul, mul_sub, mul_sub, vert i j h, vert i j h, across i j h,
      mul_comm (X i (r e)) (X j (l e)), across j i h.symm]
    ring
  obtain ⟨ia, ca⟩ := applyTests low
  obtain ⟨ib, cb⟩ := applyTests unit
  exact prefixEnergyControl hn ht hsize hkp u hu tr zero hz A ia B ib ca cb

theorem modePairing {n m : ℕ} (l r : Fin m → Fin n)
    (U : Fin n → Fin n → ℝ) (u f c : Fin n → ℝ)
    (coeff : ∀ j, c j = ∑ v, U j v * f v)
    (resolve : ∀ v, (∑ j, c j * U j v) = f v)
    (weak : ∀ j, u j * c j =
      ∑ e, (U j (l e) - U j (r e)) * (f (l e) - f (r e))) :
    (∑ j, (c j)^2) = ∑ v, (f v)^2 ∧
    (∑ j, u j * (c j)^2) = ∑ e, (f (l e) - f (r e))^2 := by
  have exchange : ∀ (d : ℕ) (X : Fin n → Fin d → ℝ) (y : Fin d → ℝ),
      (∀ i, (∑ j, c j * X j i) = y i) →
      (∑ j, c j * (∑ i, X j i * y i)) = ∑ i, (y i)^2 := by
    intro d X y h
    calc
      (∑ j, c j * (∑ i, X j i * y i))
          = ∑ j, ∑ i, c j * (X j i * y i) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, (c j * X j i) * y i := by
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro i _
              rw [← mul_assoc]
      _ = ∑ i, ∑ j, (c j * X j i) * y i := by
              rw [Finset.sum_comm]
      _ = ∑ i, (∑ j, c j * X j i) * y i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.sum_mul]
      _ = ∑ i, y i * y i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [h i]
      _ = ∑ i, (y i)^2 := by
              apply Finset.sum_congr rfl
              intro i _
              rw [pow_two]
  constructor
  · calc
      (∑ j, (c j)^2)
          = ∑ j, c j * (∑ v, U j v * f v) := by
              apply Finset.sum_congr rfl
              intro j _
              calc
                (c j)^2 = c j * c j := by rw [pow_two]
                _ = c j * (∑ v, U j v * f v) :=
                    congrArg (fun t => c j * t) (coeff j)
      _ = ∑ v, (f v)^2 := exchange n U f resolve
  · calc
      (∑ j, u j * (c j)^2)
          = ∑ j, c j * (u j * c j) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = ∑ j, c j * (∑ e, (U j (l e) - U j (r e)) * (f (l e) - f (r e))) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [weak j]
      _ = ∑ e, (f (l e) - f (r e))^2 := by
              apply exchange m (fun j e => U j (l e) - U j (r e)) (fun e => f (l e) - f (r e))
              intro e
              calc
                (∑ j, c j * (U j (l e) - U j (r e)))
                    = ∑ j, (c j * U j (l e) - c j * U j (r e)) := by
                        apply Finset.sum_congr rfl
                        intro j _
                        rw [mul_sub]
                _ = (∑ j, c j * U j (l e)) - (∑ j, c j * U j (r e)) := by
                        rw [Finset.sum_sub_distrib]
                _ = f (l e) - f (r e) := by
                        rw [resolve (l e), resolve (r e)]

theorem basisEnergyControl {n t k p : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : p+k+t = n) (hkp : k ≤ p)
    (l r : Fin (n-1) → Fin n) (distinct : ∀ e, l e ≠ r e)
    (u : Fin n → ℝ) (hu : Monotone u)
    (U : Fin n → Fin n → ℝ)
    (unit : ∀ j, (∑ v, U j v * U j v) = 1)
    (orth : ∀ v w, (∑ j, U j v * U j w) = if v = w then 1 else 0)
    (weak : ∀ j (f : Fin n → ℝ), u j * (∑ v, U j v * f v) =
      ∑ e, (U j (l e) - U j (r e)) * (f (l e) - f (r e)))
    (F : Fin k → Fin n → ℝ) (G : Fin p → Fin n → ℝ)
    (fv : ∀ i j, i ≠ j → ∀ v, F i v * F j v = 0)
    (fe : ∀ i j, i ≠ j → ∀ e, F i (l e) * F j (r e) = 0)
    (fp : ∀ i, 0 < ∑ v, (F i v)^2)
    (fc : ∀ i, (∑ e, (F i (l e) - F i (r e))^2) ≤
      (1-(Real.sqrt 5-1)/2) * ∑ v, (F i v)^2)
    (gv : ∀ i j, i ≠ j → ∀ v, G i v * G j v = 0)
    (ge : ∀ i j, i ≠ j → ∀ e, G i (l e) * G j (r e) = 0)
    (gp : ∀ i, 0 < ∑ v, (G i v)^2)
    (gc : ∀ i, (∑ e, (G i (l e) - G i (r e))^2) ≤ 1 * ∑ v, (G i v)^2) :
    let d := 2 - 2/(n:ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ j, |u j - d|)/2
    u ⟨0, by omega⟩ = 0 ∧
    (∑ j, (d - u j)) = 0 ∧
    (∀ j : Fin n, j.val < k → u j ≤ 1-ρ) ∧
    (∀ j : Fin n, j.val < p → u j ≤ 1) ∧
    (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
      (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-t) + (1-ρ) ≤ H) := by
  have resolve (f : Fin n → ℝ) (w : Fin n) :
      (∑ j, (∑ v, U j v * f v) * U j w) = f w := by
    simp only [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ v, (∑ j, U j v * U j w) * f v := by
        simp only [sum_mul, mul_right_comm (U _ _) (f _)]
      _ = f w := by simp [orth]
  have zero : ∃ j, u j = 0 := by
    by_contra! nozero
    have van (j : Fin n) : (∑ v, U j v * (1:ℝ)) = 0 := by
      apply (mul_eq_zero.mp (show u j * (∑ v, U j v * (1:ℝ)) = 0 from ?_)).resolve_left
        (nozero j)
      simpa only [sub_self, mul_zero, sum_const_zero] using weak j (fun _ => 1)
    have bad := resolve (fun _ => 1) ⟨0, by omega⟩
    simp only [van, zero_mul, sum_const_zero] at bad
    exact zero_ne_one bad
  have weight (j : Fin n) : u j =
      ∑ e, (U j (l e) - U j (r e)) * (U j (l e) - U j (r e)) := by
    simpa only [unit, mul_one] using weak j (U j)
  have tr : ∑ i, (2 - 2/(n:ℝ) - u i) = 0 := by
    have cost (e : Fin (n-1)) :
        (∑ j, (U j (l e) - U j (r e)) * (U j (l e) - U j (r e))) = 2 := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, orth,
        ite_eq_right (distinct e), ite_eq_right (distinct e).symm]
      norm_num
    rw [sum_sub_distrib]
    simp only [weight]
    rw [sum_comm]
    simp only [cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  obtain ⟨z, hz⟩ := zero
  have tests {q : ℕ} {b : ℝ} (X : Fin q → Fin n → ℝ)
      (vx : ∀ i j, i ≠ j → ∀ v, X i v * X j v = 0)
      (ex : ∀ i j, i ≠ j → ∀ e, X i (l e) * X j (r e) = 0)
      (px : ∀ i, 0 < ∑ v, (X i v)^2)
      (cx : ∀ i, (∑ e, (X i (l e) - X i (r e))^2) ≤ b * ∑ v, (X i v)^2) :
      ∃ T, EdgeTests l r u b X T := by
    let T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x j => ∑ v, U j v * ∑ i, x i * X i v
        map_add' := by
          intro x y
          funext j
          simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]
        map_smul' := by
          intro a x
          funext j
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_sum]
          apply sum_congr rfl
          intro v _
          apply sum_congr rfl
          intro i _
          rw [mul_left_comm] }
    have both (x : Fin q → ℝ) :=
      modePairing l r U u (fun v => ∑ i, x i * X i v) (T x)
        (fun _ => rfl) (resolve _) (fun j => weak j _)
    refine ⟨T, vx, ex, px, cx, fun x => (both x).1, ?_⟩
    intro x
    simpa only [mul_sub, sum_sub_distrib] using (both x).2
  obtain ⟨A, ha⟩ := tests F fv fe fp fc
  obtain ⟨B, hb⟩ := tests G gv ge gp gc
  have applyTests {q : ℕ} {b : ℝ} {X : Fin q → Fin n → ℝ}
      {T : (Fin q → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (tests : EdgeTests l r u b X T) :
      Function.Injective T ∧ ∀ x, (∑ j, (u j - b) * (T x j)^2) ≤ 0 := by
    obtain ⟨vert, across, pos, cost, mass, form⟩ := tests
    refine disjointGradients u b X (fun i e => X i (l e) - X i (r e))
      T vert ?_ pos cost mass form
    intro i j h e
    rw [sub_mul, mul_sub, mul_sub, vert i j h, vert i j h, across i j h,
      mul_comm (X i (r e)) (X j (l e)), across j i h.symm]
    ring
  have first : u ⟨0, by omega⟩ = 0 := by
    apply le_antisymm
    · exact (hu (Fin.le_def.mpr (Nat.zero_le z.val))).trans_eq hz
    · rw [weight]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨ia, ca⟩ := applyTests ha
  obtain ⟨ib, cb⟩ := applyTests hb
  exact ⟨first, tr, orderedCutoff u _ hu A ia ca, orderedCutoff u _ hu B ib cb,
    edgeEnergyControl hn ht hsize hkp l r u hu tr z hz F G A B ha hb⟩

/-! ### Test functions on branches -/

def edgeCuts {n m : ℕ} (l r : Fin m → Fin n) (S : Finset (Fin n)) : ℕ :=
  (univ.filter fun e => ¬ (l e ∈ S ↔ r e ∈ S)).card

noncomputable def cutVec {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ S then 1 else 0

theorem cutInterpolation {n m : ℕ} (l r : Fin m → Fin n)
    (A B C : Finset (Fin n)) (z : ℝ) (f : Fin n → ℝ)
    (diff : ∀ v, cutVec B v - cutVec A v = cutVec C v)
    (val : ∀ v, f v = (1-z)*cutVec A v + z*cutVec B v) :
    (∑ e, (f (l e) - f (r e))^2) =
      (1-z)*(edgeCuts l r A : ℝ) + z*(edgeCuts l r B : ℝ) -
        z*(1-z)*(edgeCuts l r C : ℝ) := by
  have hcut : ∀ S : Finset (Fin n),
      (∑ e : Fin m, (cutVec S (l e) - cutVec S (r e)) ^ 2) =
        (edgeCuts l r S : ℝ) := by
    intro S
    calc
      (∑ e : Fin m, (cutVec S (l e) - cutVec S (r e)) ^ 2)
          = ∑ e : Fin m,
              (if ¬ (l e ∈ S ↔ r e ∈ S) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hl : l e ∈ S <;> by_cases hr : r e ∈ S <;>
          simp [cutVec, hl, hr]
      _ = (edgeCuts l r S : ℝ) := by
        unfold edgeCuts
        rw [← Finset.sum_filter]
        simp
  rw [← hcut A, ← hcut B, ← hcut C]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [val (l e), val (r e), ← diff (l e), ← diff (r e)]
  ring

noncomputable def branchColumn {n : ℕ} (a : Fin n) (F : Finset (Fin n)) (z : ℝ)
    (v : Fin n) : ℝ := if v = a then z else if v ∈ F then 1 else 0

theorem branchExact {n m : ℕ} (l r : Fin m → Fin n)
    (a : Fin n) (F : Finset (Fin n)) (ha : a ∉ F)
    (children : edgeCuts l r F = F.card) (whole : edgeCuts l r (insert a F) = 1)
    (parent : edgeCuts l r {a} = F.card + 1) (z : ℝ) :
    let X := branchColumn a F z
    (∑ v, (X v)^2) = z^2 + F.card ∧
    (∑ e, (X (l e) - X (r e))^2) = z^2 + F.card*(1-z)^2 := by
  intro X
  constructor
  · have h (v : Fin n) : (X v)^2 = armVec a F (-z) v * armVec a F (-z) v := by
      by_cases hv : v = a
      · simp [X, branchColumn, armVec, hv, sq]
      · by_cases hf : v ∈ F <;> simp [X, branchColumn, armVec, hv, hf]
    simp_rw [h]
    simpa only [dot, neg_sq] using armNorm ha (-z)
  · have diff (v : Fin n) : cutVec (insert a F) v - cutVec F v = cutVec {a} v := by
      by_cases hv : v = a
      · simp [cutVec, hv, ha]
      · simp [cutVec, hv]
    have val (v : Fin n) : X v = (1-z)*cutVec F v + z*cutVec (insert a F) v := by
      by_cases hv : v = a
      · simp [cutVec, X, branchColumn, hv, ha]
      · by_cases hf : v ∈ F <;> simp [cutVec, X, branchColumn, hv, hf]
    rw [cutInterpolation l r F (insert a F) {a} z X diff val, children, whole, parent,
      Nat.cast_add, Nat.cast_one]
    ring

theorem branchCap {n m : ℕ} (l r : Fin m → Fin n)
    (a : Fin n) (F : Finset (Fin n)) (ha : a ∉ F)
    (children : edgeCuts l r F = F.card) (whole : edgeCuts l r (insert a F) = 1)
    (parent : edgeCuts l r {a} = F.card + 1) (many : 1 ≤ F.card) :
    let z := (Real.sqrt 5-1)/2
    let X := branchColumn a F z
    let mass := ∑ v, (X v)^2
    let cost := ∑ e, (X (l e) - X (r e))^2
    cost - (1-z)*mass = (1-(F.card:ℝ))*z^3 ∧
      0 < mass ∧ cost ≤ (1-z)*mass := by
  intro z X mass cost
  have hz : 0 < z ∧ z^2 + z = 1 := goldenPhi
  have hj : (1:ℝ) ≤ F.card := by exact_mod_cast many
  obtain ⟨hm, hc⟩ := branchExact l r a F ha children whole parent z
  change mass = z^2 + F.card at hm
  change cost = z^2 + F.card*(1-z)^2 at hc
  have slack : cost - (1-z)*mass = (1-(F.card:ℝ))*z^3 := by
    rw [hc, hm]
    have eq := congrArg (fun y : ℝ => (F.card:ℝ)*z*y) hz.2
    linarith only [eq]
  refine ⟨slack, by linarith [sq_nonneg z], ?_⟩
  apply sub_nonpos.mp
  rw [slack]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (pow_nonneg hz.1.le _)

theorem cutEnergyControl {n t k p : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : p+k+t = n) (hkp : k ≤ p)
    (l r : Fin (n-1) → Fin n) (distinct : ∀ e, l e ≠ r e)
    (u : Fin n → ℝ) (hu : Monotone u)
    (U : Fin n → Fin n → ℝ)
    (unit : ∀ j, (∑ v, U j v * U j v) = 1)
    (orth : ∀ v w, (∑ j, U j v * U j w) = if v = w then 1 else 0)
    (weak : ∀ j (f : Fin n → ℝ), u j * (∑ v, U j v * f v) =
      ∑ e, (U j (l e) - U j (r e)) * (f (l e) - f (r e)))
    (a : Fin k → Fin n) (C : Fin k → Finset (Fin n)) (b : Fin p → Fin n)
    (ha : ∀ i, a i ∉ C i) (hj : ∀ i, 1 ≤ (C i).card)
    (hc : ∀ i, edgeCuts l r (C i) = (C i).card)
    (hw : ∀ i, edgeCuts l r (insert (a i) (C i)) = 1)
    (hp : ∀ i, edgeCuts l r {a i} = (C i).card + 1)
    (sep : ∀ i j, i ≠ j → ∀ v, v ∈ insert (a i) (C i) → v ∉ insert (a j) (C j))
    (cross : ∀ i j, i ≠ j → ∀ e, l e ∈ insert (a i) (C i) → r e ∉ insert (a j) (C j))
    (hb : Function.Injective b)
    (off : ∀ i j, i ≠ j → ∀ e, l e = b i → r e ≠ b j)
    (one : ∀ i, edgeCuts l r {b i} = 1) :
    let d := 2 - 2/(n:ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ j, |u j - d|)/2
    u ⟨0, by omega⟩ = 0 ∧
    (∑ j, (d - u j)) = 0 ∧
    (∀ j : Fin n, j.val < k → u j ≤ 1-ρ) ∧
    (∀ j : Fin n, j.val < p → u j ≤ 1) ∧
    (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
      (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-t) + (1-ρ) ≤ H) := by
  let F := fun i => branchColumn (a i) (C i) ((Real.sqrt 5-1)/2)
  let G := fun i => branchColumn (b i) ∅ 1
  have van (i : Fin k) (v : Fin n) (h : v ∉ insert (a i) (C i)) : F i v = 0 := by
    simp only [mem_insert, not_or] at h
    simp [F, branchColumn, h.1, h.2]
  have tip (i : Fin p) (v : Fin n) (h : v ≠ b i) : G i v = 0 := by
    simp [G, branchColumn, h]
  have cap (i : Fin k) := branchCap l r (a i) (C i) (ha i) (hc i) (hw i) (hp i) (hj i)
  have leaf (i : Fin p) :
      (∑ v, (G i v)^2) = 1 ∧ (∑ e, (G i (l e) - G i (r e))^2) = 1 := by
    have emp : edgeCuts l r ∅ = 0 := by simp [edgeCuts]
    have h := branchExact l r (b i) ∅ (by simp) emp (by simpa using one i)
      (by simpa using one i) 1
    simpa [G] using h
  refine basisEnergyControl hn ht hsize hkp l r distinct u hu U unit orth weak F G
    ?_ ?_ (fun i => (cap i).2.1) (fun i => (cap i).2.2) ?_ ?_ ?_ ?_
  · intro i j hij v
    by_cases h : v ∈ insert (a i) (C i)
    · rw [van j v (sep i j hij v h), mul_zero]
    · rw [van i v h, zero_mul]
  · intro i j hij e
    by_cases h : l e ∈ insert (a i) (C i)
    · rw [van j (r e) (cross i j hij e h), mul_zero]
    · rw [van i (l e) h, zero_mul]
  · intro i j hij v
    by_cases h : v = b i
    · rw [tip j v (fun eq => hij (hb (h.symm.trans eq))), mul_zero]
    · rw [tip i v h, zero_mul]
  · intro i j hij e
    by_cases h : l e = b i
    · rw [tip j (r e) (off i j hij e h), mul_zero]
    · rw [tip i (l e) h, zero_mul]
  · intro i
    rw [(leaf i).1]
    exact zero_lt_one
  · intro i
    rw [(leaf i).2, (leaf i).1, one_mul]

/-! ### Sorting the eigenvalues -/

-- Maximize an index-weighted sum. An inversion would improve it by a swap.
theorem orderModes {n : ℕ} (u : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => u (σ i)) := by
  let score (σ : Equiv.Perm (Fin n)) := ∑ i, (i.val : ℝ) * u (σ i)
  obtain ⟨σ, _, best⟩ := exists_max_image univ score
    ⟨Equiv.refl _, mem_univ _⟩
  refine ⟨σ, ?_⟩
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · exact h ▸ le_rfl
  by_contra! bad
  let τ := (Equiv.swap i j).trans σ
  have delta : score τ - score σ =
      (i.val : ℝ) * (u (σ j) - u (σ i)) + (j.val : ℝ) * (u (σ i) - u (σ j)) := by
    unfold score
    rw [← sum_sub_distrib]
    have aux (a : Fin n) :
        (a.val : ℝ) * u (τ a) - (a.val : ℝ) * u (σ a) =
        (if a = i then (i.val : ℝ) * (u (σ j) - u (σ i)) else 0) +
        (if a = j then (j.val : ℝ) * (u (σ i) - u (σ j)) else 0) := by
      by_cases hi : a = i
      · subst a
        simp [τ, h.ne, mul_sub]
      by_cases hj : a = j
      · subst a
        simp [τ, h.ne.symm, mul_sub]
      simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    simp_rw [aux]
    simp [sum_add_distrib]
  have hv : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from h)
  have rise := mul_pos (sub_pos.mpr hv) (sub_pos.mpr bad)
  linarith only [delta, best τ (mem_univ τ), rise]

-- A square array with orthonormal rows has orthonormal columns.
theorem squareColumns {n : ℕ} (V : Fin n → Fin n → ℝ) (rows : ortho V) :
    ∀ a b, (∑ j, V j a * V j b) = if a = b then 1 else 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := combine V
      map_add' := by
        intro x y
        funext i
        simp only [combine, Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro a x
        funext i
        simp only [combine, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum] }
  have recover (x : Fin n → ℝ) (i : Fin n) : dot (L x) (V i) = x i := by
    change dot (combine V x) (V i) = _
    rw [expand]
    simp [show ∀ a b, dot (V a) (V b) = if a = b then 1 else 0 from rows]
  have inj : Function.Injective L := by
    intro x y h
    funext i
    rw [← recover x i, ← recover y i, h]
  intro a b
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective inj (unitAt a)
  have hx' (j : Fin n) : V j a = x j := by rw [← recover x j, hx, unitDot]
  simp_rw [hx']
  change L x b = _
  rw [hx]
  simp [unitAt, eq_comm]

-- The diagonal identity for the quadratic form gives the bilinear one.
theorem diagonalAction {n : ℕ} (E : Edges n) (d : ℝ) (μ : Fin n → ℝ)
    (V : Fin n → Fin n → ℝ) (spec : diagonal E d μ V)
    (i : Fin n) (x : Fin n → ℝ) :
    (μ i + d) * dot (V i) x =
      ∑ e ∈ E, (V i e.1 - V i e.2) * (x e.1 - x e.2) := by
  let y := V i
  have plus (w : Fin n → ℝ) : dot (y+x) w = dot y w + dot x w := by
    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
  have norm : dot (y+x) (y+x) = dot y y + dot x x + 2 * dot y x := by
    rw [plus, flip y (y+x), flip x (y+x), plus, plus, flip x y]
    ring
  have edges : form E (y+x) = form E y + form E x +
      2 * ∑ e ∈ E, (y e.1-y e.2)*(x e.1-x e.2) := by
    simp only [form, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Pi.add_apply]
    ring
  have mix : (∑ j, μ j * dot (y+x) (V j)^2) =
      (∑ j, μ j * dot y (V j)^2) + (∑ j, μ j * dot x (V j)^2) +
        2 * μ i * dot y x := by
    have step (j : Fin n) : μ j * dot (y+x) (V j)^2 =
        μ j * dot y (V j)^2 + μ j * dot x (V j)^2 +
        (if j = i then 2 * μ i * dot y x else 0) := by
      rw [plus, show dot y (V j) = _ from spec.1 i j]
      by_cases h : j = i
      · subst j
        rw [flip x (V i)]
        simp
        unfold y
        ring
      rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      ring
    simp_rw [step]
    simp [sum_add_distrib]
  have all := spec.2 (y+x)
  rw [edges, norm, mix, ← spec.2 y, ← spec.2 x] at all
  change (μ i + d) * dot y x = ∑ e ∈ E, (y e.1-y e.2)*(x e.1-x e.2)
  linarith only [all]

theorem diagonalCutControl {n t k p : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : p+k+t = n) (hkp : k ≤ p)
    (E : Edges n) (noLoops : ∀ e ∈ E, e.1 ≠ e.2)
    (l r : Fin (n-1) → Fin n) (idx : Fin (n-1) ≃ ↥E)
    (he : ∀ e, (idx e).val = (l e, r e))
    (μ : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (spec : diagonal E (2-2/(n:ℝ)) μ V)
    (a : Fin k → Fin n) (C : Fin k → Finset (Fin n)) (b : Fin p → Fin n)
    (ha : ∀ i, a i ∉ C i) (hj : ∀ i, 1 ≤ (C i).card)
    (hc : ∀ i, edgeCuts l r (C i) = (C i).card)
    (hw : ∀ i, edgeCuts l r (insert (a i) (C i)) = 1)
    (hp : ∀ i, edgeCuts l r {a i} = (C i).card + 1)
    (sep : ∀ i j, i ≠ j → ∀ v, v ∈ insert (a i) (C i) → v ∉ insert (a j) (C j))
    (cross : ∀ i j, i ≠ j → ∀ e, l e ∈ insert (a i) (C i) → r e ∉ insert (a j) (C j))
    (hb : Function.Injective b)
    (off : ∀ i j, i ≠ j → ∀ e, l e = b i → r e ≠ b j)
    (one : ∀ i, edgeCuts l r {b i} = 1) :
    let d := 2 - 2/(n:ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ j, |μ j|)/2
    ∃ σ : Equiv.Perm (Fin n),
      let u := fun i => μ (σ i) + d
      Monotone u ∧ u ⟨0, by omega⟩ = 0 ∧
      (∑ j, (d - u j)) = 0 ∧
      (∀ j : Fin n, j.val < k → u j ≤ 1-ρ) ∧
      (∀ j : Fin n, j.val < p → u j ≤ 1) ∧
      (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
        (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-t) + (1-ρ) ≤ H) := by
  intro d ρ H
  obtain ⟨σ, ord⟩ := orderModes μ
  let U := fun i => V (σ i)
  let u := fun i => μ (σ i) + d
  have hu : Monotone u := fun _ _ h => add_le_add_left (ord h) d
  have rows : ortho U := by
    intro i j
    simpa only [U, σ.injective.eq_iff] using spec.1 (σ i) (σ j)
  have unit (j : Fin n) : (∑ v, U j v * U j v) = 1 := by
    simpa [dot] using rows j j
  have distinct (i : Fin (n-1)) : l i ≠ r i := by
    have h := noLoops _ (idx i).property
    rw [he i] at h
    exact h
  have weak (j : Fin n) (x : Fin n → ℝ) :
      u j * (∑ v, U j v * x v) =
        ∑ e, (U j (l e)-U j (r e))*(x (l e)-x (r e)) := by
    refine (diagonalAction E d μ V spec (σ j) x).trans ?_
    symm
    refine sum_bij (fun i _ => (idx i).val) (fun i _ => (idx i).property)
      (fun i _ j _ h => idx.injective (Subtype.ext h)) ?_ ?_
    · intro e h
      exact ⟨idx.symm ⟨e,h⟩, mem_univ _, by simp⟩
    · intro i _
      rw [he i]
  have result := cutEnergyControl hn ht hsize hkp l r distinct u hu U unit
    (squareColumns U rows) weak a C b ha hj hc hw hp sep cross hb off one
  have mass : (∑ j, |u j - (2 - 2/(n:ℝ))|) = ∑ j, |μ j| := by
    simp only [u, d, add_sub_cancel_right]
    exact Equiv.sum_comp σ (fun j => |μ j|)
  dsimp only at result
  rw [mass] at result
  exact ⟨σ, hu, result⟩

/-! ### From layers to test functions -/

-- Outside sources already account for the entire non-core edge budget.
theorem exhaustOuter {n : ℕ} (E : Edges n) (C D : Finset (Fin n))
    (size : C.card + D.card = n) (ne : E.card + 1 = n)
    (core : C.card ≤ (inside C E).card + 1) (apart : Disjoint C D)
    (up : Fin n → Fin n) (existsEdge : ∀ x ∈ D, (x,up x) ∈ E) :
    0 < C.card ∧ (inside C E).card + 1 = C.card ∧ E = inside C E ∪ pick D up := by
  have sub : inside C E ∪ pick D up ⊆ E := by
    apply union_subset (filter_subset _ _)
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact existsEdge x hx
  have dis : Disjoint (inside C E) (pick D up) := by
    apply disjoint_left.mpr
    intro e he ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mp apart (mem_filter.mp he).2.1 hx
  have num : (inside C E ∪ pick D up).card = (inside C E).card + D.card := by
    rw [card_union_of_disjoint dis]
    unfold pick
    rw [card_image_of_injOn (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  have le := card_le_card sub
  exact ⟨by omega, by omega, (eq_of_subset_of_card_le sub (by omega)).symm⟩

-- Count crossing edges by their sources, in the enumeration used by diagonalCutControl.
theorem crossingSources {n : ℕ} (E : Edges n) (C D : Finset (Fin n))
    (up : Fin n → Fin n) (ex : E = inside C E ∪ pick D up)
    (apart : Disjoint C D) (idx : Fin (n-1) ≃ ↥E)
    (S T : Finset (Fin n)) (hs : S ⊆ D) (ht : T ⊆ D)
    (test : ∀ x ∈ D, (¬ (x ∈ S ↔ up x ∈ S)) ↔ x ∈ T) :
    edgeCuts (fun i => (idx i).val.1) (fun i => (idx i).val.2) S = T.card := by
  have hit (i : Fin (n-1)) (h : ¬ ((idx i).val.1 ∈ S ↔ (idx i).val.2 ∈ S)) :
      (idx i).val.1 ∈ T ∧ (idx i).val.2 = up (idx i).val.1 := by
    have hi : (idx i).val ∈ inside C E ∪ pick D up :=
      (congrArg (fun U => (idx i).val ∈ U) ex).mp (idx i).property
    rcases mem_union.mp hi with hc | hd
    · obtain ⟨h1,h2⟩ := (mem_filter.mp hc).2
      exact (h ⟨fun a => (disjoint_left.mp apart h1 (hs a)).elim,
        fun b => (disjoint_left.mp apart h2 (hs b)).elim⟩).elim
    obtain ⟨x,hx,he⟩ := mem_image.mp hd
    rw [← he] at h ⊢
    exact ⟨(test x hx).mp h, rfl⟩
  unfold edgeCuts
  refine card_bij (fun i _ => (idx i).val.1)
    (fun i hi => (hit i (mem_filter.mp hi).2).1) ?_ ?_
  · intro i hi j hj eq
    apply idx.injective
    apply Subtype.ext
    exact Prod.ext eq (by rw [(hit i (mem_filter.mp hi).2).2, (hit j (mem_filter.mp hj).2).2, eq])
  · intro x hx
    have mem : (x,up x) ∈ E := by
      rw [ex]
      exact mem_union_right _ (mem_image.mpr ⟨x,ht hx,rfl⟩)
    refine ⟨idx.symm ⟨_,mem⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact (test x (ht hx)).mpr hx
    · rw [Equiv.apply_symm_apply]

theorem nearCoreMargin {n : ℕ} (hn : 2 ≤ n)
    (E : Edges n) (C A B : Finset (Fin n)) (ne : E.card + 1 = n)
    (h : NearCore E C A B) (μ : Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (spec : diagonal E (2*(E.card:ℝ)/n) μ V) :
    let k := (A.filter fun a => ∃ b ∈ B, (b,a) ∈ E).card
    let p := n - C.card - k
    let d := 2 - 2/(n:ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ j, |μ j|)/2
    0 < C.card ∧ p+k+C.card = n ∧ k ≤ p ∧
    ∃ σ : Equiv.Perm (Fin n),
      let u := fun i => μ (σ i) + d
      Monotone u ∧ u ⟨0, by omega⟩ = 0 ∧
      (∑ j, (d - u j)) = 0 ∧
      (∀ j : Fin n, j.val < k → u j ≤ 1-ρ) ∧
      (∀ j : Fin n, j.val < p → u j ≤ 1) ∧
      (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
        (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-C.card) + (1-ρ) ≤ H) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  choose! g hg using h.attach
  choose! f hf using h.extend
  let D := A ∪ B
  let up (x : Fin n) := if x ∈ A then g x else f x
  have dis : Disjoint C D := disjoint_union_right.mpr ⟨h.ca,h.cb⟩
  have size : C.card + D.card = n := by
    have cover : C ∪ D = univ := (union_assoc C A B).symm.trans h.cover
    rw [← card_union_of_disjoint dis, cover, card_univ, Fintype.card_fin]
  have onA (x) (ha : x ∈ A) : up x ∈ C ∧ (x,up x) ∈ E := by
    simp only [up, ite_eq_left ha]
    exact hg x ha
  have onB (x) (hb : x ∈ B) : up x ∈ A ∧ (x,up x) ∈ E := by
    have na := disjoint_left.mp h.ab.symm hb
    simp only [up, ite_eq_right na]
    exact hf x hb
  have chosen (x) (hx : x ∈ D) : (x,up x) ∈ E := by
    rcases mem_union.mp hx with ha | hb
    · exact (onA x ha).2
    · exact (onB x hb).2
  obtain ⟨pos,_,ex⟩ := exhaustOuter E C D size ne h.core dis up chosen
  have unique {x y} (hx : x ∈ D) (he : (x,y) ∈ E) : y = up x := by
    rw [ex] at he
    rcases mem_union.mp he with hc | hd
    · exact (disjoint_left.mp dis (mem_filter.mp hc).2.1 hx).elim
    obtain ⟨z,_,hz⟩ := mem_image.mp hd
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    rfl
  let K := B.image up
  let P := D \ K
  have ka : K ⊆ A := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (onB x hx).1
  have kd : K ⊆ D := fun _ hx => mem_union_left _ (ka hx)
  have ident : (A.filter fun a => ∃ b ∈ B, (b,a) ∈ E) = K := by
    ext a
    rw [mem_filter]
    constructor
    · rintro ⟨_,b,hb,he⟩
      exact mem_image.mpr ⟨b,hb,(unique (mem_union_right _ hb) he).symm⟩
    · intro ha
      refine ⟨ka ha,?_⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact ⟨b,hb,(onB b hb).2⟩
  have count : P.card = n - C.card - K.card := by
    unfold P
    rw [card_sdiff_of_subset kd]
    omega
  have parts : P.card + K.card + C.card = n := by
    have := card_le_card kd
    omega
  have bp : B ⊆ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hx,fun hK => disjoint_left.mp h.ab (ka hK) hx⟩
  have kp : K.card ≤ P.card := le_trans card_image_le (card_le_card bp)
  have cent : 2*(E.card:ℝ)/n = 2-2/(n:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have ne' : (E.card:ℝ)+1 = n := by exact_mod_cast ne
    field_simp
    linarith
  rw [cent] at spec
  let idx : Fin (n-1) ≃ ↥E := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥E = n-1 by rw [Fintype.card_coe]; omega)).symm
  let l (e) := (idx e).val.1
  let r (e) := (idx e).val.2
  have dest (e) (he : l e ∈ D) : r e = up (l e) := unique he (idx e).property
  let roots := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let leaves := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let a (i : Fin K.card) := (roots i).val
  let b (i : Fin P.card) := (leaves i).val
  have ainj : Function.Injective a := fun _ _ eq => roots.injective (Subtype.ext eq)
  have binj : Function.Injective b := fun _ _ eq => leaves.injective (Subtype.ext eq)
  have ak (i) : a i ∈ K := (roots i).property
  have bp' (i) : b i ∈ P := (leaves i).property
  let F (i : Fin K.card) := D.filter fun x => up x = a i
  have fd (i) : F i ⊆ D := filter_subset _ _
  have sd (i) : insert (a i) (F i) ⊆ D := insert_subset (kd (ak i)) (fd i)
  have ad (i) : ({a i} : Finset (Fin n)) ⊆ D := singleton_subset_iff.mpr (kd (ak i))
  have bd (i) : ({b i} : Finset (Fin n)) ⊆ D :=
    singleton_subset_iff.mpr (mem_sdiff.mp (bp' i)).1
  have fb (i) : F i ⊆ B := by
    intro x hx
    obtain ⟨hd,eq⟩ := mem_filter.mp hx
    rcases mem_union.mp hd with ha | hb
    · exact (disjoint_left.mp dis (onA x ha).1 (eq.symm ▸ kd (ak i))).elim
    · exact hb
  have outside (i) : a i ∉ F i := fun hf' => disjoint_left.mp h.ab (ka (ak i)) (fb i hf')
  have many (i) : 1 ≤ (F i).card := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (ak i)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_union_right _ hx,eq⟩⟩
  have np (x) (hx : x ∈ D) : up x ∉ P := by
    intro hh
    obtain ⟨hd,nk⟩ := mem_sdiff.mp hh
    rcases mem_union.mp hx with ha | hb
    · exact disjoint_left.mp dis (onA x ha).1 hd
    · exact nk (mem_image_of_mem up hb)
  have nf (i x) (hx : x ∈ D) : up x ∉ F i := fun h' => np x hx (bp (fb i h'))
  have pre (i x) (hx : x ∈ D) : up x = a i ↔ x ∈ F i :=
    ⟨fun eq => mem_filter.mpr ⟨hx,eq⟩,fun h' => (mem_filter.mp h').2⟩
  have sep (i j) (hij : i ≠ j) (x) (hi : x ∈ insert (a i) (F i)) :
      x ∉ insert (a j) (F j) := by
    intro hj
    rcases mem_insert.mp hi with rfl | fi <;> rcases mem_insert.mp hj with eq | fj
    · exact hij (ainj eq)
    · exact disjoint_left.mp h.ab (ka (ak i)) (fb j fj)
    · subst x
      exact disjoint_left.mp h.ab (ka (ak j)) (fb i fi)
    · exact hij (ainj ((mem_filter.mp fi).2.symm.trans (mem_filter.mp fj).2))
  have cross (i j) (hij : i ≠ j) (e) (hi : l e ∈ insert (a i) (F i)) :
      r e ∉ insert (a j) (F j) := by
    have hd := sd i hi
    rw [dest e hd]
    simp only [mem_insert, pre j _ hd, nf j _ hd, or_false]
    exact fun fj => sep i j hij _ hi (mem_insert_of_mem fj)
  have cut := crossingSources E C D up ex dis idx
  have child (i) : edgeCuts l r (F i) = (F i).card := by
    apply cut _ _ (fd i) (fd i)
    intro x hx
    simp [nf i x hx]
  have whole (i) : edgeCuts l r (insert (a i) (F i)) = 1 := by
    refine (cut _ _ (sd i) (ad i) ?_).trans (card_singleton _)
    intro x hx
    by_cases eq : x = a i
    · subst x
      simp [pre i _ hx, nf i _ hx, outside i]
    · simp [eq, pre i _ hx, nf i _ hx]
  have parent (i) : edgeCuts l r {a i} = (F i).card + 1 := by
    refine (cut _ _ (ad i) (sd i) ?_).trans (card_insert_of_notMem (outside i))
    intro x hx
    by_cases eq : x = a i
    · subst x
      simp [pre i _ hx, outside i]
    · simp [eq, pre i _ hx]
  have off (i j) (_ : i ≠ j) (e) (he : l e = b i) : r e ≠ b j := by
    have hd : l e ∈ D := he.symm ▸ (mem_sdiff.mp (bp' i)).1
    rw [dest e hd]
    exact fun eq => np _ hd (eq.symm ▸ bp' j)
  have one (i) : edgeCuts l r {b i} = 1 := by
    refine (cut _ _ (bd i) (bd i) ?_).trans (card_singleton _)
    intro x hx
    have no : up x ≠ b i := fun eq => np _ hx (eq.symm ▸ bp' i)
    simp [no]
  rw [ident]
  dsimp only
  rw [← count]
  exact ⟨pos,parts,kp,diagonalCutControl hn pos parts kp E h.noLoops l r idx (fun _ => rfl)
    μ V spec a F b outside many child whole parent sep cross binj off one⟩

/-! ### From a graph to edge sums -/

-- Each undirected pair occurs exactly once, including core edges.
theorem singleEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Edges n)
    (both : ∀ a b, G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E)
    (once : ∀ a b, (a,b) ∈ E → (b,a) ∉ E)
    (C : Finset (Fin n)) :
    E.card = G.edgeFinset.card ∧
    (inside C E).card = (G.induce (C : Set (Fin n))).edgeFinset.card := by
  have bij (S : Finset (Fin n)) :
      (inside S E).card = (G.edgeFinset.filter fun e => e.toFinset ⊆ S).card := by
    refine card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      obtain ⟨he,ha,hb⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((both a b).mpr (.inl he)), ?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
      · exact ha
      · exact hb
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
      change s(a,b) = s(c,d) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (once a b (mem_filter.mp hab).1 (mem_filter.mp hcd).1).elim
    · intro z
      induction z using Sym2.inductionOn with
      | _ a b =>
        intro hz
        obtain ⟨he,sub⟩ := mem_filter.mp hz
        have ha : a ∈ S := sub (by simp)
        have hb : b ∈ S := sub (by simp)
        rcases (both a b).mp (SimpleGraph.mem_edgeFinset.mp he) with h | h
        · exact ⟨(a,b),mem_filter.mpr ⟨h,ha,hb⟩,rfl⟩
        · exact ⟨(b,a),mem_filter.mpr ⟨h,hb,ha⟩,Sym2.eq_swap⟩
  constructor
  · simpa [inside] using bij univ
  · rw [bij, SimpleGraph.card_filter_edgeFinset_toFinset_subset]

-- Sum both directed contributions over a single representative.
theorem pairSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Edges n)
    (both : ∀ a b, G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E)
    (once : ∀ a b, (a,b) ∈ E → (b,a) ∉ E)
    (f : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b ∈ G.neighborFinset a, f a b) =
    ∑ e ∈ E, (f e.1 e.2 + f e.2 e.1) := by
  have half (g : Fin n → Fin n → ℝ) :
      (∑ e ∈ E, g e.1 e.2) = ∑ a, ∑ b, if (a,b) ∈ E then g a b else 0 := by
    have t : E = univ.filter (fun z => z ∈ E) := by ext; simp
    conv => lhs; rw [t, sum_filter, Fintype.sum_prod_type]
  have split (a b : Fin n) : (if G.Adj a b then f a b else 0) =
      (if (a,b) ∈ E then f a b else 0) + (if (b,a) ∈ E then f a b else 0) := by
    by_cases h : (a,b) ∈ E
    · simp [h, once a b h, (both a b).mpr (.inl h)]
    · simp [both, h]
  rw [sum_add_distrib, half f, half (fun a b => f b a)]
  simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter, split, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem eigenRows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Edges n)
    (both : ∀ a b, G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E)
    (once : ∀ a b, (a,b) ∈ E → (b,a) ∉ E)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) (d : ℝ) :
    diagonal E d (fun i => L i - d) V := by
  refine ⟨rows, ?_⟩
  intro x
  have recover (a : Fin n) : (∑ j, dot x (V j) * V j a) = x a := by
    simp only [dot, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, squareColumns V rows]
    simp
  have mixed (i : Fin n) :
      (∑ e ∈ E, (V i e.1 - V i e.2) * (x e.1 - x e.2)) = L i * dot x (V i) := by
    have h := pairSum G E both once (fun a b => x a * (V i a - V i b))
    rw [← show (∑ a, ∑ b ∈ G.neighborFinset a, x a * (V i a - V i b)) =
        ∑ e ∈ E, (V i e.1 - V i e.2) * (x e.1 - x e.2) by
          rw [h]
          apply sum_congr rfl
          intro e _
          ring]
    rw [dot, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, eig]
    ring
  have energy : form E x = ∑ i, L i * dot x (V i)^2 := by
    conv =>
      rhs
      arg 2
      ext i
      rw [sq, ← mul_assoc, ← mixed, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sq]
    conv =>
      rhs
      arg 2
      ext i
      rw [mul_right_comm, mul_comm (V i e.1 - V i e.2), mul_sub (dot x (V i))]
    rw [← sum_mul, sum_sub_distrib, recover, recover]
  have norm : dot x x = ∑ i, dot x (V i)^2 := by
    conv =>
      rhs
      arg 2
      ext i
      rw [sq, dot, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    conv =>
      rhs
      arg 2
      ext i
      rw [mul_left_comm]
    rw [← mul_sum]
    exact congrArg (x a * ·) (recover a).symm
  simp only [energy, norm, sub_mul, sum_sub_distrib, mul_sum]

-- The bounds for a tree with given layers A and B.
theorem graphMargin {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C A B : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (ca : Disjoint C A) (cb : Disjoint C B) (ab : Disjoint A B) (cover : C ∪ A ∪ B = univ)
    (prev : ∀ a ∈ A, ∃ c ∈ C, G.Adj a c) (nextLayer : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) :
    let k := (A.filter fun a => ∃ b ∈ B, G.Adj a b).card
    let p := n - C.card - k
    let d := (∑ i, L i) / (n : ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ i, |L i - d|)/2
    d = 2 - 2/(n:ℝ) ∧ k ≤ p ∧
      (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
      (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-C.card) + (1-ρ) ≤ H) := by
  let level (x : Fin n) : ℕ := if x ∈ B then 2 else if x ∈ A then 1 else 0
  let E : Edges n := univ.filter fun e => G.Adj e.1 e.2 ∧
    (level e.2 < level e.1 ∨ (level e.2 = level e.1 ∧ e.1 < e.2))
  have mem (a b : Fin n) : (a,b) ∈ E ↔ G.Adj a b ∧
      (level b < level a ∨ (level b = level a ∧ a < b)) := by simp [E]
  have both (a b : Fin n) : G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E := by
    rw [mem, mem]
    constructor
    · intro h
      have ne := h.ne
      have rev := h.symm
      rcases lt_trichotomy (level a) (level b) with lt | eq | gt
      · exact .inr ⟨rev, .inl lt⟩
      · rcases ne.lt_or_gt with ab' | ba'
        · exact .inl ⟨h,.inr ⟨eq.symm,ab'⟩⟩
        · exact .inr ⟨rev,.inr ⟨eq,ba'⟩⟩
      · exact .inl ⟨h,.inl gt⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  have once (a b : Fin n) : (a,b) ∈ E → (b,a) ∉ E := by
    rw [mem, mem]
    rintro ⟨_,h⟩ ⟨_,k⟩
    omega
  obtain ⟨total, internal⟩ := singleEdges G E both once C
  have ne : E.card + 1 = n := by rw [total, tree.card_edgeFinset, Fintype.card_fin]
  have subtree : (G.induce (C : Set (Fin n))).IsTree :=
    ⟨core,tree.isAcyclic.induce _⟩
  have low (a) (ha : a ∈ A) : level a = 1 := by
    simp [level, ha, disjoint_left.mp ab ha]
  have high (b) (hb : b ∈ B) : level b = 2 := by simp [level, hb]
  have down (a b) (ha : a ∈ A) (hb : b ∈ B) : (b,a) ∈ E ↔ G.Adj a b := by
    rw [mem, low a ha, high b hb]
    simp [G.adj_comm]
  have info : NearCore E C A B := by
    refine ⟨?_,?_,ca,cb,ab,cover,?_,?_⟩
    · rintro ⟨a,b⟩ he
      exact ((mem a b).mp he).1.ne
    · rw [internal, subtree.card_edgeFinset]
      simp
    · intro a ha
      obtain ⟨c,hc,hac⟩ := prev a ha
      refine ⟨c,hc,(mem a c).mpr ⟨hac,.inl ?_⟩⟩
      rw [low a ha]
      simp [level, disjoint_left.mp ca hc, disjoint_left.mp cb hc]
    · intro b hb
      obtain ⟨a,ha,hba⟩ := nextLayer b hb
      exact ⟨a,ha,(down a b ha hb).mpr hba.symm⟩
  have parents : (A.filter fun a => ∃ b ∈ B, (b,a) ∈ E) =
      (A.filter fun a => ∃ b ∈ B, G.Adj a b) := by
    apply filter_congr
    intro a ha
    exact exists_congr fun b => and_congr_right fun hb => down a b ha hb
  let d := 2 - 2/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cent : 2*(E.card:ℝ)/n = d := by
    have ne' : (E.card:ℝ)+1 = n := by exact_mod_cast ne
    unfold d
    field_simp
    linarith
  have spec := eigenRows G E both once L V rows eig d
  have result := nearCoreMargin hn E C A B ne info (fun i => L i - d) V (by rwa [cent])
  dsimp only at result
  rw [parents] at result
  obtain ⟨_,_,kp,σ,_,_,trace,_,_,first,second⟩ := result
  have mean : (∑ i, L i) / (n:ℝ) = d := by
    change (∑ j, (d - (L (σ j) - d + d))) = 0 at trace
    simp only [sub_add_cancel, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Equiv.sum_comp σ L] at trace
    rw [div_eq_iff hn'.ne', mul_comm]
    exact (sub_eq_zero.mp trace).symm
  dsimp only
  rw [mean]
  exact ⟨rfl,kp,first,second⟩

/-- Bounds (1) and (2): `A` and `B` are the vertices at distance one and two from the core. -/
theorem coreBound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) :
    let A := univ.filter fun a => a ∉ C ∧ ∃ c ∈ C, G.dist a c = 1
    let B := univ.filter fun b => (∀ c ∈ C, 1 < G.dist b c) ∧ ∃ c ∈ C, G.dist b c = 2
    let k := (A.filter fun a => ∃ b ∈ B, G.Adj a b).card
    let p := n - C.card - k
    let d := (∑ i, L i) / (n : ℝ)
    let ρ := (Real.sqrt 5-1)/2
    let H := (∑ i, |L i - d|)/2
    d = 2 - 2/(n:ℝ) ∧ k ≤ p ∧
      (p:ℝ)*(d-1) + ρ*k + (1-ρ) ≤ H ∧
      (6 ≤ n → ((1+ρ)/2 - 1/(n:ℝ))*((n:ℝ)-C.card) + (1-ρ) ≤ H) := by
  intro A B
  have one (a) : a ∈ A ↔ a ∉ C ∧ ∃ c ∈ C, G.dist a c = 1 := by simp [A]
  have two (b) : b ∈ B ↔ (∀ c ∈ C, 1 < G.dist b c) ∧ ∃ c ∈ C, G.dist b c = 2 := by
    simp [B]
  have ca : Disjoint C A := disjoint_left.mpr fun a h ha => ((one a).mp ha).1 h
  have cb : Disjoint C B := by
    apply disjoint_left.mpr
    intro b h hb
    have no := ((two b).mp hb).1 b h
    simp at no
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨c,hc,eq⟩ := ((one a).mp ha).2
    exact (ne_of_gt (((two a).mp hb).1 c hc)) eq
  have cover : C ∪ A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ C ∪ A
    · exact mem_union_left _ h
    have far (c) (hc : c ∈ C) : 1 < G.dist x c := by
      have out : x ∉ C := fun hx => h (mem_union_left _ hx)
      have pos := tree.connected.pos_dist_of_ne (show x ≠ c by rintro rfl; exact out hc)
      have ne : G.dist x c ≠ 1 := fun eq =>
        h (mem_union_right _ ((one x).mpr ⟨out,c,hc,eq⟩))
      omega
    obtain ⟨c,hc,le⟩ := radius x
    have := far c hc
    exact mem_union_right _ ((two x).mpr ⟨far,c,hc,by omega⟩)
  have prev (a) (ha : a ∈ A) : ∃ c ∈ C, G.Adj a c := by
    obtain ⟨c,hc,eq⟩ := ((one a).mp ha).2
    exact ⟨c,hc,SimpleGraph.dist_eq_one_iff_adj.mp eq⟩
  have step (b) (hb : b ∈ B) : ∃ a ∈ A, G.Adj b a := by
    obtain ⟨far,c,hc,eq⟩ := (two b).mp hb
    obtain ⟨w,hw⟩ := tree.connected.exists_walk_length_eq_dist b c
    rw [eq] at hw
    cases w with
    | nil => simp at hw
    | @cons _ a _ h tail =>
      have out : a ∉ C := by
        intro ha
        have gt := far a ha
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at gt
        exact (lt_irrefl _ gt)
      have len : tail.length = 1 := by simpa using hw
      exact ⟨a,(one a).mpr ⟨out,c,hc,SimpleGraph.dist_eq_one_iff_adj.mpr
        (tail.adj_of_length_eq_one len)⟩,h⟩
  exact graphMargin hn G tree C A B core ca cb ab cover prev step L V rows eig

/-! ### Existence of an orthonormal eigenbasis -/

def act (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (a : Fin n) : ℝ := ∑ b, M a b * x b

theorem dot_line (x y z : Fin n → ℝ) (t : ℝ) :
    dot x (fun a => y a + t * z a) = dot x y + t * dot x z := by
  simp only [dot, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem act_line (M : Fin n → Fin n → ℝ) (y z : Fin n → ℝ) (t : ℝ) :
    act M (fun a => y a + t * z a) = fun a => act M y a + t * act M z a := by
  funext a
  exact dot_line (M a) y z t

theorem dot_scale (x y : Fin n → ℝ) (c : ℝ) : dot x (fun a => c * y a) = c * dot x y := by
  rw [dot, dot, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scale_dot (x y : Fin n → ℝ) (c : ℝ) : dot (fun a => c * x a) y = c * dot x y := by
  rw [flip, dot_scale, flip]

theorem dot_act (M : Fin n → Fin n → ℝ) (symm : ∀ a b, M a b = M b a) (x y : Fin n → ℝ) :
    dot x (act M y) = dot (act M x) y := by
  simp only [dot, act, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [symm b a]
  ring

theorem dot_self_eq_zero {x : Fin n → ℝ} (h : dot x x = 0) : x = 0 := by
  funext a
  exact mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h a (mem_univ a))

/-- One more unit eigenvector, orthogonal to the ones already found. -/
theorem nextMode {m : ℕ} (hm : m < n) (M : Fin n → Fin n → ℝ)
    (symm : ∀ a b, M a b = M b a) (L : Fin m → ℝ) (V : Fin m → Fin n → ℝ)
    (eig : ∀ i a, act M (V i) a = L i * V i a) :
    ∃ (l : ℝ) (x : Fin n → ℝ), dot x x = 1 ∧ (∀ i, dot (V i) x = 0) ∧
      ∀ a, act M x a = l * x a := by
  -- a nonzero vector orthogonal to V
  obtain ⟨y, hy, y0⟩ : ∃ y : Fin n → ℝ, (∀ i, dot (V i) y = 0) ∧ y ≠ 0 := by
    let T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun x i => dot (V i) x
        map_add' := by intro x y; funext i; simp [dot, mul_add, sum_add_distrib]
        map_smul' := by
          intro c x; funext i
          simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun _ _ => by ring }
    by_contra! none
    have inj : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      exact none x fun i => congrFun hx i
    have h := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let K : Set (Fin n → ℝ) := {x | dot x x = 1 ∧ ∀ i, dot (V i) x = 0}
  -- rescaling into K
  have scale (w : Fin n → ℝ) (hw : ∀ i, dot (V i) w = 0) (pos : 0 < dot w w) :
      (fun a => (Real.sqrt (dot w w))⁻¹ * w a) ∈ K := by
    have hs := Real.sq_sqrt pos.le
    have h0 : Real.sqrt (dot w w) ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
    refine ⟨?_, fun i => by rw [dot_scale, hw i, mul_zero]⟩
    rw [dot_scale, scale_dot, ← mul_assoc, ← mul_inv, ← sq, hs,
      inv_mul_cancel₀ pos.ne']
  have posOf (w : Fin n → ℝ) (hw : w ≠ 0) : 0 < dot w w :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hw (dot_self_eq_zero h.symm)
  have cont (u : Fin n → ℝ) : Continuous fun x : Fin n → ℝ => dot u x := by
    unfold dot; fun_prop
  have comp : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : K = {x | dot x x = 1} ∩ ⋂ i, {x | dot (V i) x = 0} := by
        ext x; simp [K]
      rw [e]
      refine (isClosed_eq (by unfold dot; fun_prop) continuous_const).inter ?_
      exact isClosed_iInter fun i => isClosed_eq (cont _) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
      rintro x ⟨hx, _⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro a
      have h : x a * x a ≤ dot x x :=
        single_le_sum (f := fun a => x a * x a) (fun _ _ => mul_self_nonneg _) (mem_univ a)
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le]
      constructor <;> nlinarith
  obtain ⟨x, xK, best⟩ := comp.exists_isMaxOn ⟨_, scale y hy (posOf y y0)⟩
    (f := fun x => dot x (act M x)) (by unfold dot act; fun_prop)
  obtain ⟨x1, xV⟩ := xK
  let l := dot x (act M x)
  -- the quadratic form is at most l times the squared length on the whole subspace
  have cap (w : Fin n → ℝ) (hw : ∀ i, dot (V i) w = 0) : dot w (act M w) ≤ l * dot w w := by
    by_cases w0 : w = 0
    · subst w0; simp [dot]
    have pos := posOf w w0
    have h : dot (fun a => (Real.sqrt (dot w w))⁻¹ * w a)
        (act M fun a => (Real.sqrt (dot w w))⁻¹ * w a) ≤ l := best (scale w hw pos)
    have e : dot (fun a => (Real.sqrt (dot w w))⁻¹ * w a)
        (act M fun a => (Real.sqrt (dot w w))⁻¹ * w a) =
        ((Real.sqrt (dot w w))^2)⁻¹ * dot w (act M w) := by
      have h (a) : act M (fun a => (Real.sqrt (dot w w))⁻¹ * w a) a =
          (Real.sqrt (dot w w))⁻¹ * act M w a := dot_scale (M a) w _
      rw [show (act M fun a => (Real.sqrt (dot w w))⁻¹ * w a) = _ from funext h, dot_scale,
        scale_dot, ← mul_assoc, ← mul_inv, ← sq]
    rw [e, Real.sq_sqrt pos.le, inv_mul_le_iff₀ pos] at h
    linarith
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, z = fun a => act M x a + (-l) * x a := ⟨_, rfl⟩
  have zV (i) : dot (V i) z = 0 := by
    rw [hz, dot_line, dot_act M symm, xV i, mul_zero, add_zero]
    have e : dot (act M (V i)) x = L i * dot (V i) x := by
      rw [dot, dot, mul_sum]
      exact sum_congr rfl fun a _ => by rw [eig i a]; ring
    rw [e, xV i, mul_zero]
  have xz : dot x z = 0 := by rw [hz, dot_line, x1]; ring
  have zM : dot z (act M x) = dot z z := by
    have e : dot z z = dot z (act M x) + (-l) * dot z x := by
      conv_lhs => rw [show dot z z = dot z (fun a => act M x a + (-l) * x a) by rw [← hz]]
      exact dot_line _ _ _ _
    rw [e, flip z x, xz]; ring
  have key (t : ℝ) : 2 * t * dot z z + t^2 * (dot z (act M z) - l * dot z z) ≤ 0 := by
    have h := cap (fun a => x a + t * z a) fun i => by rw [dot_line, xV, zV]; ring
    have q : dot (fun a => x a + t * z a) (act M fun a => x a + t * z a) =
        l + 2 * t * dot z z + t^2 * dot z (act M z) := by
      have xM : dot x (act M z) = dot z z := by rw [dot_act M symm, flip, zM]
      rw [act_line, dot_line, flip _ (act M x), flip _ (act M z), dot_line, dot_line,
        flip (act M x) x, flip (act M x) z, zM, flip (act M z) x,
        flip (act M z) z, xM]
      change l + _ + _ = _
      ring
    have s : dot (fun a => x a + t * z a) (fun a => x a + t * z a) = 1 + t^2 * dot z z := by
      rw [dot_line, flip _ x, flip _ z, dot_line, dot_line, flip z x, xz, x1]
      ring
    rw [q, s] at h
    linarith
  have zz : dot z z = 0 := by
    have nonneg : 0 ≤ dot z z := sum_nonneg fun _ _ => mul_self_nonneg _
    by_contra ne
    have pos : 0 < dot z z := lt_of_le_of_ne nonneg (Ne.symm ne)
    let D := dot z (act M z) - l * dot z z
    have hD : 0 < |D| + 1 := by positivity
    have h := key (dot z z * (|D| + 1)⁻¹)
    change 2 * (dot z z * (|D| + 1)⁻¹) * dot z z + (dot z z * (|D| + 1)⁻¹)^2 * D ≤ 0 at h
    have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (|D| + 1))
    have e : (|D| + 1)^2 * (2 * (dot z z * (|D| + 1)⁻¹) * dot z z +
        (dot z z * (|D| + 1)⁻¹)^2 * D) = (dot z z)^2 * (2 * (|D| + 1) + D) := by field_simp
    rw [e, mul_zero] at hm
    have up : 0 < 2 * (|D| + 1) + D := by linarith [neg_abs_le D, abs_nonneg D]
    exact absurd hm (not_le.mpr (mul_pos (pow_pos pos 2) up))
  refine ⟨l, x, x1, xV, fun a => ?_⟩
  have h := congrFun (dot_self_eq_zero zz) a
  rw [hz] at h
  change act M x a + (-l) * x a = 0 at h
  linarith

/-- A real symmetric matrix has a full orthonormal system of eigenvectors. -/
theorem eigenSystem (M : Fin n → Fin n → ℝ) (symm : ∀ a b, M a b = M b a) :
    ∃ (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ), ortho V ∧
      ∀ i a, act M (V i) a = L i * V i a := by
  have step (m : ℕ) (hm : m ≤ n) : ∃ (L : Fin m → ℝ) (V : Fin m → Fin n → ℝ), ortho V ∧
      ∀ i a, act M (V i) a = L i * V i a := by
    induction m with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨L, V, rows, eig⟩ := ih (by omega)
      obtain ⟨l, x, x1, xV, hx⟩ := nextMode (by omega) M symm L V eig
      refine ⟨Fin.cons l L, Fin.cons x V, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simpa using x1
        · simpa [flip x, (Fin.succ_ne_zero j).symm] using xV j
        · simpa using xV i
        · simpa using rows i j
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa using eig i
  exact step n le_rfl

/-- The combinatorial Laplacian of every finite graph has an orthonormal eigenbasis. -/
theorem laplacianBasis (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ), ortho V ∧
      ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) = L i * V i a := by
  let M (a b : Fin n) : ℝ := (if a = b then (G.degree a : ℝ) else 0) - if G.Adj a b then 1 else 0
  have symm (a b) : M a b = M b a := by
    by_cases h : a = b
    · rw [h]
    · simp [M, h, Ne.symm h, G.adj_comm a b]
  obtain ⟨L, V, rows, eig⟩ := eigenSystem M symm
  refine ⟨L, V, rows, fun i a => ?_⟩
  rw [← eig i a]
  simp [act, M, sub_mul, sum_sub_distrib, SimpleGraph.neighborFinset_eq_filter, sum_filter]

/-! ### Two consequences of the main bound -/

/-- The arithmetic behind bound (3). -/
theorem reduceAll {t j : ℕ} (h2 : 2 ≤ n) (tpos : 0 < t) (tle : t ≤ n) (kp : j ≤ n - t - j) :
    ((1+phi)/2 - 1/(n:ℝ))*((n:ℝ)-t) ≤
      ((n - t - j : ℕ) : ℝ)*(2-2/(n:ℝ)-1) + phi*j + (1-phi) := by
  have size : (((n - t - j : ℕ) : ℝ)) + j = (n:ℝ) - t := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show n - t - j + j + t = n by omega)
  have wide : (((n - t - j : ℕ) : ℝ)) - j ≤ (n:ℝ) - 1 := by
    have h : n - t - j + 1 ≤ n + j := by omega
    have h' : (((n - t - j : ℕ) : ℝ)) + 1 ≤ (n:ℝ) + j := by exact_mod_cast h
    linarith
  have kp' : (j:ℝ) ≤ ((n - t - j : ℕ) : ℝ) := by exact_mod_cast kp
  rw [← size]
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h2
  generalize (((n - t - j : ℕ) : ℝ)) = p at *
  generalize (j:ℝ) = q at *
  generalize (n:ℝ) = N at *
  have hN : 0 < N := by linarith
  have small : phi ≤ 62/100 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    unfold phi
    nlinarith [Real.sqrt_nonneg 5]
  have quad : 2*N - 2 ≤ (1-phi)*(N^2+N) := by
    nlinarith [sq_nonneg (N-2), mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ N^2+N by positivity)]
  have slack : (p-q)*(2-(1-phi)*N) ≤ 2*(1-phi)*N := by
    rcases le_total (2-(1-phi)*N) 0 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr kp') (neg_nonneg.mpr h)]
    · nlinarith [mul_le_mul_of_nonneg_right wide h]
  have e : (p*(2-2/N-1) + phi*q + (1-phi)) - ((1+phi)/2-1/N)*(p+q) =
      (2*(1-phi)*N - (p-q)*(2-(1-phi)*N))/(2*N) := by field_simp; ring
  have : 0 ≤ (2*(1-phi)*N - (p-q)*(2-(1-phi)*N))/(2*N) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- Without the additive term the reduced bound holds for every order, not only for `n ≥ 6`. -/
theorem weakBound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) :
    ((1+phi)/2 - 1/(n:ℝ))*((n:ℝ)-C.card) ≤ (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 := by
  have tpos : 0 < C.card := by
    obtain ⟨x, hx⟩ := core.nonempty
    exact card_pos.mpr ⟨x, hx⟩
  have tle : C.card ≤ n := by simpa using card_le_univ C
  by_cases h2 : 2 ≤ n
  · have main := coreBound h2 G tree C core radius L V rows eig
    dsimp only at main
    obtain ⟨mean, kp, first, _⟩ := main
    rw [mean] at first ⊢
    exact (reduceAll h2 tpos tle kp).trans first
  · have h : n = C.card := by omega
    have z : (n:ℝ) - C.card = 0 := by rw [← h, sub_self]
    rw [z, mul_zero]
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

/-- If the core contains no leaf, the bound improves the degree bound `(1-2/n)·ℓ + 1`, where `ℓ` is
the number of leaves, by `φ(k-1)`. -/
theorem leafBound (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (C : Finset (Fin n)) (core : (G.induce (C : Set (Fin n))).Connected)
    (radius : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2) (inner : ∀ c ∈ C, G.degree c ≠ 1)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) :
    let A := univ.filter fun a => a ∉ C ∧ ∃ c ∈ C, G.dist a c = 1
    let B := univ.filter fun b => (∀ c ∈ C, 1 < G.dist b c) ∧ ∃ c ∈ C, G.dist b c = 2
    let k := (A.filter fun a => ∃ b ∈ B, G.Adj a b).card
    let l := (univ.filter fun v => G.degree v = 1).card
    (1-2/(n:ℝ))*l + 1 + phi*((k:ℝ)-1) ≤ (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 := by
  intro A B k l
  have main := coreBound hn G tree C core radius L V rows eig
  dsimp only at main
  obtain ⟨mean, _, first, _⟩ := main
  change ((n - C.card - k : ℕ) : ℝ)*((∑ i, L i)/(n:ℝ)-1) + phi*k + (1-phi) ≤ _ at first
  rw [mean] at first
  let K := A.filter fun a => ∃ b ∈ B, G.Adj a b
  let F := univ.filter fun v => G.degree v = 1
  have ck : Disjoint C K := by
    apply disjoint_left.mpr
    intro x hx hk
    exact (mem_filter.mp (mem_filter.mp hk).1).2.1 hx
  have cf : Disjoint C F := by
    apply disjoint_left.mpr
    intro x hx hf
    exact inner x hx (mem_filter.mp hf).2
  have kf : Disjoint K F := by
    apply disjoint_left.mpr
    intro x hk hf
    obtain ⟨ha, b, hb, xb⟩ := mem_filter.mp hk
    obtain ⟨_, c, hc, xc⟩ := (mem_filter.mp ha).2
    have xc := SimpleGraph.dist_eq_one_iff_adj.mp xc
    have bc : b ≠ c := by
      rintro rfl
      have := (mem_filter.mp hb).2.1 b hc
      simp at this
    have two : ({b, c} : Finset (Fin n)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset _ _).mpr xb
      · rw [mem_singleton.mp hy]; exact (G.mem_neighborFinset _ _).mpr xc
    have := card_le_card two
    rw [card_pair bc, SimpleGraph.card_neighborFinset_eq_degree, (mem_filter.mp hf).2] at this
    omega
  have total : C.card + K.card + F.card ≤ n := by
    rw [← card_union_of_disjoint ck, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨cf, kf⟩)]
    simpa using card_le_univ (C ∪ K ∪ F)
  have more : (l:ℝ) ≤ ((n - C.card - k : ℕ) : ℝ) := by
    have : F.card ≤ n - C.card - K.card := by omega
    exact_mod_cast this
  have hd : 0 ≤ 1 - 2/(n:ℝ) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr this)
  have := mul_le_mul_of_nonneg_left more hd
  rw [mean]
  change (1-2/(n:ℝ))*(l:ℝ) + 1 + phi*((k:ℝ)-1) ≤ _
  linarith

/-! ### The core of a tree of diameter at least four -/

/-- The neighbours of `v` that are not leaves. -/
def innerNbrs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter fun u => G.degree u ≠ 1

/-- The vertices that remain after the leaves are removed twice. -/
def stem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  univ.filter fun v => G.degree v ≠ 1 ∧ 1 < (innerNbrs G v).card

/-- The leaves of the tree that remains after the leaves are removed once. -/
def secondLeaves (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  univ.filter fun v => G.degree v ≠ 1 ∧ (innerNbrs G v).card = 1

section Stem

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem mem_innerNbrs {u v : Fin n} : u ∈ innerNbrs G v ↔ G.Adj v u ∧ G.degree u ≠ 1 := by
  simp [innerNbrs]

theorem mem_stem {v : Fin n} : v ∈ stem G ↔ G.degree v ≠ 1 ∧ 1 < (innerNbrs G v).card := by
  simp [stem]

omit [DecidableRel G.Adj] in
theorem pathStep {x y : Fin n} {p : G.Walk x y} (hp : p.IsPath) {i : ℕ} (hi : i+2 ≤ p.length) :
    G.Adj (p.getVert (i+1)) (p.getVert i) ∧ G.Adj (p.getVert (i+1)) (p.getVert (i+2)) ∧
      p.getVert i ≠ p.getVert (i+2) := by
  refine ⟨(p.adj_getVert_succ (by omega)).symm, p.adj_getVert_succ (by omega), fun h => ?_⟩
  have := hp.getVert_injOn (show i ≤ p.length by omega) (show i+2 ≤ p.length from hi) h
  omega

theorem pathDegree {x y : Fin n} {p : G.Walk x y} (hp : p.IsPath) {i : ℕ} (hi : i+2 ≤ p.length) :
    G.degree (p.getVert (i+1)) ≠ 1 := by
  obtain ⟨a, b, ne⟩ := pathStep hp hi
  have : 1 < (G.neighborFinset (p.getVert (i+1))).card := one_lt_card.mpr
    ⟨_, (G.mem_neighborFinset _ _).mpr a, _, (G.mem_neighborFinset _ _).mpr b, ne⟩
  rw [G.card_neighborFinset_eq_degree] at this
  omega

/-- A path between two vertices that are not leaves contains no leaf. -/
theorem pathInner {x y : Fin n} {p : G.Walk x y} (hp : p.IsPath) (hx : G.degree x ≠ 1)
    (hy : G.degree y ≠ 1) {i : ℕ} (hi : i ≤ p.length) : G.degree (p.getVert i) ≠ 1 := by
  rcases i with - | i
  · rw [p.getVert_zero]; exact hx
  · rcases Nat.lt_or_ge (i+1) p.length with h | h
    · exact pathDegree hp h
    · rw [p.getVert_of_length_le h]; exact hy

theorem pathStem {x y : Fin n} {p : G.Walk x y} (hp : p.IsPath) {i : ℕ} (hi : i+2 ≤ p.length)
    (h0 : G.degree (p.getVert i) ≠ 1) (h2 : G.degree (p.getVert (i+2)) ≠ 1) :
    p.getVert (i+1) ∈ stem G := by
  obtain ⟨a, b, ne⟩ := pathStep hp hi
  exact mem_stem.mpr ⟨pathDegree hp hi, one_lt_card.mpr
    ⟨_, mem_innerNbrs.mpr ⟨a, h0⟩, _, mem_innerNbrs.mpr ⟨b, h2⟩, ne⟩⟩

omit [DecidableRel G.Adj] in
theorem inducedConnected (con : G.Connected) (F : Finset (Fin n)) (hF : F.Nonempty)
    (closed : ∀ x ∈ F, ∀ y ∈ F, ∀ p : G.Walk x y, p.IsPath → ∀ i ≤ p.length, p.getVert i ∈ F) :
    (G.induce (F : Set (Fin n))).Connected := by
  obtain ⟨z, hz⟩ := hF
  have : Nonempty (F : Set (Fin n)) := ⟨⟨z, hz⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨p, hp, _⟩ := con.exists_path_of_dist x y
  refine ⟨p.induce _ fun v hv => ?_⟩
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  exact closed x hx y hy p hp i hi

theorem stemConnected (con : G.Connected) (ne : (stem G).Nonempty) :
    (G.induce (stem G : Set (Fin n))).Connected := by
  refine inducedConnected con _ ne fun x hx y hy p hp i hi => ?_
  have good := fun j (hj : j ≤ p.length) =>
    pathInner hp (mem_stem.mp hx).1 (mem_stem.mp hy).1 hj
  rcases i with - | i
  · simpa using hx
  · rcases Nat.lt_or_ge (i+1) p.length with h | h
    · exact pathStem hp h (good _ (by omega)) (good _ h)
    · rw [p.getVert_of_length_le h]; exact hy

theorem stemRadius (con : G.Connected) (ne : (stem G).Nonempty) (x : Fin n) :
    ∃ c ∈ stem G, G.dist x c ≤ 2 := by
  obtain ⟨z, hz⟩ := ne
  obtain ⟨p, hp, hd⟩ := con.exists_path_of_dist x z
  by_cases h : p.length ≤ 2
  · exact ⟨z, hz, by omega⟩
  have h1 := pathDegree hp (i := 0) (by omega)
  have h3 : G.degree (p.getVert 3) ≠ 1 := by
    rcases Nat.lt_or_ge 3 p.length with h | h
    · exact pathDegree hp (i := 2) h
    · rw [p.getVert_of_length_le h]; exact (mem_stem.mp hz).1
  refine ⟨p.getVert 2, pathStem hp (i := 1) (by omega) h1 h3, ?_⟩
  refine (SimpleGraph.dist_le (p.take 2)).trans ?_
  simp

/-- The vertices counted by `k` for the core `stem G`. -/
theorem stemLayer (con : G.Connected) (ne : (stem G).Nonempty) :
    ((univ.filter fun a => a ∉ stem G ∧ ∃ c ∈ stem G, G.dist a c = 1).filter fun a =>
      ∃ b ∈ univ.filter (fun b => (∀ c ∈ stem G, 1 < G.dist b c) ∧ ∃ c ∈ stem G, G.dist b c = 2),
        G.Adj a b) = secondLeaves G := by
  ext a
  simp only [secondLeaves, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨out, c, hc, h1⟩, b, ⟨far, -⟩, hab⟩
    have hac := SimpleGraph.dist_eq_one_iff_adj.mp h1
    have hbc : b ≠ c := by
      rintro rfl
      have := far b hc
      simp at this
    have deg : 1 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact one_lt_card.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab, c,
        (G.mem_neighborFinset _ _).mpr hac, hbc⟩
    have pos : 0 < (innerNbrs G a).card :=
      card_pos.mpr ⟨c, mem_innerNbrs.mpr ⟨hac, (mem_stem.mp hc).1⟩⟩
    have le : ¬ 1 < (innerNbrs G a).card := fun h => out (mem_stem.mpr ⟨by omega, h⟩)
    exact ⟨by omega, by omega⟩
  · rintro ⟨deg, one⟩
    have out : a ∉ stem G := fun h => by have := (mem_stem.mp h).2; omega
    -- the first step towards the core already lands in the core
    have next : ∃ c ∈ stem G, G.Adj a c := by
      obtain ⟨z, hz⟩ := ne
      obtain ⟨p, hp, -⟩ := con.exists_path_of_dist a z
      have hl : p.length ≠ 0 := fun h => out (by rw [p.eq_of_length_eq_zero h]; exact hz)
      have adj : G.Adj a (p.getVert 1) := by
        simpa using p.adj_getVert_succ (i := 0) (by omega)
      refine ⟨p.getVert 1, ?_, adj⟩
      rcases Nat.lt_or_ge 1 p.length with h | h
      · exact pathStem hp (i := 0) h (by rw [p.getVert_zero]; exact deg)
          (pathInner hp deg (mem_stem.mp hz).1 h)
      · rw [p.getVert_of_length_le h]; exact hz
    obtain ⟨c, hc, hac⟩ := next
    -- a second neighbour is a leaf
    have two : 1 < (G.neighborFinset a).card := by
      have : 0 < (G.neighborFinset a).card :=
        card_pos.mpr ⟨c, (G.mem_neighborFinset _ _).mpr hac⟩
      rw [G.card_neighborFinset_eq_degree] at this ⊢
      omega
    obtain ⟨b, hb, hbc⟩ := exists_mem_ne two c
    have hab := (G.mem_neighborFinset _ _).mp hb
    have leaf : G.degree b = 1 := by
      by_contra h
      have : 1 < (innerNbrs G a).card := one_lt_card.mpr
        ⟨b, mem_innerNbrs.mpr ⟨hab, h⟩, c, mem_innerNbrs.mpr ⟨hac, (mem_stem.mp hc).1⟩, hbc⟩
      omega
    have only (u : Fin n) (hu : G.Adj b u) : u = a := by
      rw [← G.card_neighborFinset_eq_degree, card_eq_one] at leaf
      obtain ⟨w, hw⟩ := leaf
      have h1 := (G.mem_neighborFinset _ _).mpr hu
      have h2 := (G.mem_neighborFinset _ _).mpr hab.symm
      rw [hw, mem_singleton] at h1 h2
      rw [h1, h2]
    have far (e : Fin n) (he : e ∈ stem G) : 1 < G.dist b e := by
      have h0 : G.dist b e ≠ 0 := fun h => by
        have := con.dist_eq_zero_iff.mp h
        subst this
        exact (mem_stem.mp he).1 leaf
      have h1 : G.dist b e ≠ 1 := fun h => by
        have := only e (SimpleGraph.dist_eq_one_iff_adj.mp h)
        subst this
        exact out he
      omega
    refine ⟨⟨out, c, hc, SimpleGraph.dist_eq_one_iff_adj.mpr hac⟩, b, ⟨far, c, hc, ?_⟩, hab⟩
    have := SimpleGraph.dist_le (.cons hab.symm (.cons hac .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
    have := far c hc
    omega

theorem stemNonempty (con : G.Connected) (far : ∃ x y, 4 ≤ G.dist x y) : (stem G).Nonempty := by
  obtain ⟨x, y, h⟩ := far
  obtain ⟨p, hp, hd⟩ := con.exists_path_of_dist x y
  exact ⟨_, pathStem hp (i := 1) (by omega) (pathDegree hp (i := 0) (by omega))
    (pathDegree hp (i := 2) (by omega))⟩

/-- A tree with a nonempty stem has at least two second leaves. -/
theorem twoSecondLeaves (tree : G.IsTree) (ne : (stem G).Nonempty) :
    2 ≤ (secondLeaves G).card := by
  classical
  let F : Finset (Fin n) := univ.filter fun v => G.degree v ≠ 1
  have mem (v : Fin n) : v ∈ F ↔ G.degree v ≠ 1 := by simp [F]
  obtain ⟨z, hz⟩ := ne
  have hzF : z ∈ F := (mem z).mpr (mem_stem.mp hz).1
  have con : (G.induce (F : Set (Fin n))).Connected :=
    inducedConnected tree.connected F ⟨z, hzF⟩ fun x hx y hy p hp i hi =>
      (mem _).mpr (pathInner hp ((mem x).mp hx) ((mem y).mp hy) hi)
  have small : (G.induce (F : Set (Fin n))).IsTree := ⟨con, tree.isAcyclic.induce _⟩
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (innerNbrs G z).card by
    have := (mem_stem.mp hz).2; omega)
  have hw := mem_innerNbrs.mp hw
  have : Nontrivial (F : Set (Fin n)) :=
    ⟨⟨z, hzF⟩, ⟨w, (mem w).mpr hw.2⟩, fun h => hw.1.ne (congrArg Subtype.val h)⟩
  have deg (v : (F : Set (Fin n))) :
      (G.induce (F : Set (Fin n))).degree v = (innerNbrs G v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact mem_innerNbrs.mpr ⟨hu, (mem _).mp u.2⟩
    · intro u hu
      have hu := mem_innerNbrs.mp hu
      exact ⟨⟨u, (mem u).mpr hu.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu.1, rfl⟩
  obtain ⟨u, v, huv, hu, hv⟩ := small.exists_ne_and_degree_eq_one
  have get (v : (F : Set (Fin n))) (h : (innerNbrs G v).card = 1) : v.1 ∈ secondLeaves G := by
    simp only [secondLeaves, mem_filter, mem_univ, true_and]
    exact ⟨(mem _).mp v.2, h⟩
  exact one_lt_card.mpr ⟨u, get u ((deg u).symm.trans (by convert hu)), v,
    get v ((deg v).symm.trans (by convert hv)), fun h => huv (Subtype.ext h)⟩

end Stem

/-- For a tree of diameter at least four the degree bound `(1-2/n)·ℓ + 1` can be raised by
`φ(ℓ' - 1)`, where `ℓ' ≥ 2` counts the leaves left after all leaves are removed. -/
theorem diameterBound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tree : G.IsTree) (far : ∃ x y, 4 ≤ G.dist x y)
    (L : Fin n → ℝ) (V : Fin n → Fin n → ℝ) (rows : ortho V)
    (eig : ∀ i a, (G.degree a : ℝ) * V i a - (∑ b ∈ G.neighborFinset a, V i b) =
      L i * V i a) :
    let l := (univ.filter fun v => G.degree v = 1).card
    let l' := (secondLeaves G).card
    2 ≤ l' ∧
      (1-2/(n:ℝ))*l + 1 + phi*((l':ℝ)-1) ≤ (∑ i, |L i - (∑ i, L i)/(n:ℝ)|)/2 := by
  have con := tree.connected
  have ne := stemNonempty con far
  have hn : 2 ≤ n := by
    obtain ⟨x, y, h⟩ := far
    by_contra hn
    have : x = y := Fin.ext (by omega)
    subst this
    simp at h
  have h := leafBound hn G tree (stem G) (stemConnected con ne) (stemRadius con ne)
    (fun c hc => (mem_stem.mp hc).1) L V rows eig
  dsimp only at h
  rw [stemLayer con ne] at h
  exact ⟨twoSecondLeaves tree ne, h⟩

/-! ### The spectrum is read off from any complete system of dual eigenvectors -/

-- A nonzero determinant has a nonzero term, which pairs the two lists of eigenvalues.
theorem matchSpectrum {J : Type} [Fintype J] (e : Fin n ≃ J) (c : Fin n → J → ℝ)
    (inj : ∀ x : Fin n → ℝ, (∀ j, ∑ i, x i * c i j = 0) → x = 0)
    (L : Fin n → ℝ) (δ : J → ℝ) (h : ∀ i j, L i * c i j = δ j * c i j) :
    ∃ σ : Fin n ≃ J, ∀ i, L i = δ (σ i) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c i (e j)
  have det : A.det ≠ 0 := by
    intro zero
    obtain ⟨x, x0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr zero
    apply x0
    apply inj
    intro j
    have := congrFun hx (e.symm j)
    simpa [Matrix.vecMul, dotProduct, A] using this
  rw [Matrix.det_apply] at det
  obtain ⟨τ, _, ht⟩ := exists_ne_zero_of_sum_ne_zero det
  have prod : ∏ i, A (τ i) i ≠ 0 := fun h0 => ht (by rw [h0, smul_zero])
  refine ⟨τ.symm.trans e, fun i => ?_⟩
  have ne : c i (e (τ.symm i)) ≠ 0 := by
    have := prod_ne_zero_iff.mp prod (τ.symm i) (mem_univ _)
    simpa [A] using this
  exact mul_right_cancel₀ ne (h i _)

/-! ### The subdivided star as a graph -/

def armRel (m a b : ℕ) : Prop := (a = 0 ∧ 1 ≤ b ∧ b ≤ m) ∨ (1 ≤ a ∧ a ≤ m ∧ b = a + m)

instance (m a b : ℕ) : Decidable (armRel m a b) := by unfold armRel; infer_instance

/-- Vertex `0` is the hub, `1, …, m` are its neighbours and `i + m` is a leaf attached to `i`. -/
def subStar (m : ℕ) : SimpleGraph (Fin (2*m+1)) where
  Adj a b := armRel m a b ∨ armRel m b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by unfold armRel at h; omega⟩

instance (m : ℕ) : DecidableRel (subStar m).Adj := fun a b => by
  unfold subStar; infer_instance

theorem starAdj {m : ℕ} (a b : Fin (2*m+1)) :
    (subStar m).Adj a b ↔ armRel m a b ∨ armRel m b a := Iff.rfl

def hub (m : ℕ) : Fin (2*m+1) := ⟨0, by omega⟩
def inner {m : ℕ} (i : Fin m) : Fin (2*m+1) := ⟨i+1, by omega⟩
def tip {m : ℕ} (i : Fin m) : Fin (2*m+1) := ⟨i+1+m, by omega⟩

theorem hubVal (m : ℕ) : (hub m).val = 0 := rfl
theorem innerVal {m : ℕ} (i : Fin m) : (inner i).val = i+1 := rfl
theorem tipVal {m : ℕ} (i : Fin m) : (tip i).val = i+1+m := rfl

theorem starCases {m : ℕ} (x : Fin (2*m+1)) :
    x = hub m ∨ (∃ i, x = inner i) ∨ ∃ i, x = tip i := by
  rcases Nat.eq_zero_or_pos x.val with h | h
  · exact .inl (Fin.ext h)
  by_cases hm : x.val ≤ m
  · exact .inr (.inl ⟨⟨x.val-1, by omega⟩, Fin.ext (by simp [inner]; omega)⟩)
  · exact .inr (.inr ⟨⟨x.val-1-m, by omega⟩, Fin.ext (by simp [tip]; omega)⟩)

theorem hubInner {m : ℕ} (i : Fin m) : (subStar m).Adj (hub m) (inner i) := by
  exact (starAdj _ _).mpr (.inl (.inl ⟨rfl, Nat.succ_pos _, i.isLt⟩))

theorem innerTip {m : ℕ} (i : Fin m) : (subStar m).Adj (inner i) (tip i) := by
  exact (starAdj _ _).mpr (.inl (.inr ⟨Nat.succ_pos _, i.isLt, rfl⟩))

theorem starDist {m : ℕ} (x : Fin (2*m+1)) :
    (subStar m).Reachable (hub m) x ∧ (subStar m).dist x (hub m) ≤ 2 := by
  rcases starCases x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨.refl _, by simp⟩
  · exact ⟨(hubInner i).reachable,
      (SimpleGraph.dist_le (.cons (hubInner i).symm .nil)).trans (by simp)⟩
  · exact ⟨(hubInner i).reachable.trans (innerTip i).reachable,
      (SimpleGraph.dist_le (.cons (innerTip i).symm (.cons (hubInner i).symm .nil))).trans
        (by simp)⟩

theorem starTree (m : ℕ) : (subStar m).IsTree := by
  have conn : (subStar m).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨hub m, fun x => (starDist x).1⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
  have low := conn.card_vert_le_card_edgeSet_add_one
  let up (v : Fin (2*m+1)) : Fin (2*m+1) := if v.val ≤ m then hub m else ⟨v.val-m, by omega⟩
  have sub : (subStar m).edgeFinset ⊆ (univ.erase (hub m)).image fun v => s(v, up v) := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b =>
      intro h
      have key (a b : Fin (2*m+1)) (h : armRel m a b) :
          s(a,b) ∈ (univ.erase (hub m)).image fun v => s(v, up v) := by
        refine mem_image.mpr ⟨b, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
        · intro e
          have : b.val = 0 := congrArg Fin.val e
          unfold armRel at h; omega
        · have e : up b = a := by
            apply Fin.ext
            unfold armRel at h
            by_cases hb : b.val ≤ m
            · have e : up b = hub m := ite_eq_left hb
              rw [e, hubVal]; omega
            · have e : up b = ⟨b.val-m, by omega⟩ := ite_eq_right hb
              rw [e]; change b.val - m = a.val; omega
          change s(b, up b) = s(a, b)
          rw [e]; exact Sym2.eq_swap
      rcases (starAdj a b).mp (SimpleGraph.mem_edgeFinset.mp h) with h | h
      · exact key a b h
      · rw [Sym2.eq_swap]; exact key b a h
  have high := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at high
  have same : Nat.card (subStar m).edgeSet = (subStar m).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [same, Nat.card_eq_fintype_card, Fintype.card_fin] at low ⊢
  omega

/-- The Laplacian of `subStar (k+1)`, read on hub, inner vertices and leaves, is `lap`. -/
def read (f : Fin (2*(k+1)+1) → ℝ) : Values k :=
  (f (hub (k+1)), fun i => f (inner i), fun i => f (tip i))

theorem readLap (f : Fin (2*(k+1)+1) → ℝ) :
    read (fun a => ((subStar (k+1)).degree a : ℝ) * f a -
      ∑ b ∈ (subStar (k+1)).neighborFinset a, f b) = lap (read f) := by
  have nHub : (subStar (k+1)).neighborFinset (hub (k+1)) =
      univ.map ⟨inner, fun i j h => Fin.ext (by simpa [inner] using h)⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, starAdj]
    simp only [mem_map, mem_univ, true_and]
    constructor
    · intro h
      have h0 := hubVal (k+1)
      have hx : 1 ≤ x.val ∧ x.val ≤ k+1 := by unfold armRel at h; omega
      exact ⟨⟨x.val-1, by omega⟩, Fin.ext (show x.val-1+1 = x.val by omega)⟩
    · rintro ⟨i, rfl⟩
      exact .inl (.inl ⟨rfl, Nat.succ_pos _, i.isLt⟩)
  have nInner (i : Fin (k+1)) : (subStar (k+1)).neighborFinset (inner i) =
      {hub (k+1), tip i} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, starAdj]
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    have := hubVal (k+1)
    have := innerVal i
    have := tipVal i
    have := i.isLt
    have := x.isLt
    unfold armRel
    omega
  have nTip (i : Fin (k+1)) : (subStar (k+1)).neighborFinset (tip i) = {inner i} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, starAdj]
    simp only [mem_singleton, Fin.ext_iff]
    have := innerVal i
    have := tipVal i
    have := i.isLt
    have := x.isLt
    unfold armRel
    omega
  have ne (i : Fin (k+1)) : hub (k+1) ≠ tip i := by
    intro h; have := congrArg Fin.val h; simp [hub, tip] at this
  simp only [read, lap, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp [nHub, total]; rfl
  · simp [nInner, card_pair (ne i), sum_pair (ne i)]; ring
  · simp [nTip]

abbrev ModeIndex (k : ℕ) := Fin 3 ⊕ Fin k ⊕ Fin k

def flat (z : Modes k) : ModeIndex k → ℝ :=
  Sum.elim ![z.1, z.2.1.1, z.2.1.2] (Sum.elim (fun i => (z.2.2 i).1) fun i => (z.2.2 i).2)

def flatValue (a b : ℝ) : ModeIndex k → ℝ :=
  Sum.elim (residual a b) (Sum.elim (fun _ => 2+phi) fun _ => 1-phi)

theorem flatDiag (a b : ℝ) (z : Modes k) (j : ModeIndex k) :
    flat (diag a b phi z) j = flatValue a b j * flat z j := by
  rcases j with j | j | j
  · fin_cases j <;> simp [flat, flatValue, diag, residual]
  · rfl
  · rfl

theorem flatZero {z : Modes k} (h : ∀ j, flat z j = 0) : z = 0 := by
  refine Prod.ext (h (.inl 0)) (Prod.ext (Prod.ext (h (.inl 1)) (h (.inl 2))) ?_)
  exact funext fun i => Prod.ext (h (.inr (.inl i))) (h (.inr (.inr i)))

/-- Every orthonormal eigenbasis of the subdivided star has the listed eigenvalues. -/
theorem starSpectrum {a b : ℝ} (bij : Function.Injective (coords (k:=k) a b phi))
    (act : ∀ w : Values k, coords a b phi (lap w) = diag a b phi (coords a b phi w))
    (L : Fin (2*(k+1)+1) → ℝ) (V : Fin (2*(k+1)+1) → Fin (2*(k+1)+1) → ℝ) (rows : ortho V)
    (eig : ∀ i x, ((subStar (k+1)).degree x : ℝ) * V i x -
      (∑ y ∈ (subStar (k+1)).neighborFinset x, V i y) = L i * V i x) :
    ∃ σ : Fin (2*(k+1)+1) ≃ ModeIndex k, ∀ i, L i = flatValue a b (σ i) := by
  have add (x y : Values k) : coords a b phi (x+y) = coords a b phi x + coords a b phi y := by
    simpa using starLinear a b phi 1 x y
  have zero : coords (k:=k) a b phi 0 = 0 := by simpa using add 0 0
  have mul (s : ℝ) (x : Values k) : coords a b phi (s • x) = s • coords a b phi x := by
    simpa [zero] using starLinear a b phi s x 0
  let Ψ : (Fin (2*(k+1)+1) → ℝ) →ₗ[ℝ] (ModeIndex k → ℝ) :=
    { toFun := fun f => flat (coords a b phi (read f))
      map_add' := by
        intro x y
        rw [show read (x+y) = read x + read y from rfl, add]
        funext j
        rcases j with j | j | j
        · fin_cases j <;> rfl
        · rfl
        · rfl
      map_smul' := by
        intro s x
        rw [show read (s • x) = s • read x from rfl, mul]
        funext j
        rcases j with j | j | j
        · fin_cases j <;> rfl
        · rfl
        · rfl }
  have eqv : Fintype.card (Fin (2*(k+1)+1)) = Fintype.card (ModeIndex k) := by
    simp only [ModeIndex, Fintype.card_sum, Fintype.card_fin]; omega
  refine matchSpectrum (Fintype.equivOfCardEq eqv) (fun i j => Ψ (V i) j) ?_ L (flatValue a b) ?_
  · intro x hx
    have h0 : Ψ (combine V x) = 0 := by
      have e : combine V x = ∑ i, x i • V i := by
        funext y; simp [combine, Finset.sum_apply]
      rw [e, map_sum]
      funext j
      simpa [Finset.sum_apply] using hx j
    have r0 : read (combine V x) = 0 := bij ((flatZero fun j => congrFun h0 j).trans zero.symm)
    have c0 : combine V x = 0 := by
      funext y
      rcases starCases y with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact congrArg Prod.fst r0
      · exact congrFun (congrArg (fun w => w.2.1) r0) i
      · exact congrFun (congrArg (fun w => w.2.2) r0) i
    funext i
    have h := expand V x (V i)
    rw [c0] at h
    simp_rw [show ∀ p q, dot (V p) (V q) = if p = q then 1 else 0 from rows] at h
    simpa [dot] using h.symm
  · intro i j
    have h : Ψ (fun x => L i * V i x) j = flatValue a b j * Ψ (V i) j := by
      rw [show (fun x => L i * V i x) = _ from (funext (eig i)).symm]
      change flat (coords a b phi (read _)) j = _
      rw [readLap, act, flatDiag]
      rfl
    rw [← h, show (fun x => L i * V i x) = L i • V i from rfl, map_smul]
    rfl

/-! ### Sharpness -/

/-- Both constants are best possible: for every `ε > 0` there are arbitrarily large trees with a
one-vertex core whose half-energy is within `ε` of the bound. -/
theorem sharpTree (ε : ℝ) (he : 0 < ε) (M : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ M ≤ m ∧ (subStar m).IsTree ∧
      ((subStar m).induce ((({hub m} : Finset _)) : Set (Fin (2*m+1)))).Connected ∧
      (∀ x, ∃ c ∈ ({hub m} : Finset _), (subStar m).dist x c ≤ 2) ∧
      ∀ (L : Fin (2*m+1) → ℝ) (V : Fin (2*m+1) → Fin (2*m+1) → ℝ), ortho V →
        (∀ i a, ((subStar m).degree a : ℝ) * V i a - (∑ b ∈ (subStar m).neighborFinset a, V i b) =
          L i * V i a) →
        let N : ℝ := ((2*m+1 : ℕ) : ℝ)
        (∑ i, |L i - (∑ i, L i)/N|)/2 < ((1+phi)/2 - 1/N)*(N-1) + (1-phi) + ε := by
  obtain ⟨k, a, b, hk, hM, bij, act, _, small⟩ := sharpStar ε he M
  have core : ((subStar (k+1)).induce
      ((({hub (k+1)} : Finset _)) : Set (Fin (2*(k+1)+1)))).Connected := by
    rw [coe_singleton]
    exact ⟨.of_subsingleton⟩
  have radius (x : Fin (2*(k+1)+1)) :
      ∃ c ∈ ({hub (k+1)} : Finset _), (subStar (k+1)).dist x c ≤ 2 :=
    ⟨hub (k+1), mem_singleton_self _, (starDist x).2⟩
  refine ⟨k+1, hk, by omega, starTree _, core, radius, ?_⟩
  intro L V rows eig N
  have mean := (coreBound (by omega) (subStar (k+1)) (starTree _) {hub (k+1)} core radius
    L V rows eig).1
  change (∑ i, |L i - (∑ i, L i)/((2*(k+1)+1 : ℕ):ℝ)|)/2 < _
  rw [mean]
  obtain ⟨σ, hs⟩ := starSpectrum bij.1 act L V rows eig
  have hN : N = 2*((k:ℝ)+1)+1 := by simp [N]
  have total : (∑ i, |L i - (2 - 2/N)|) =
      (k:ℝ)*(|(2+phi)-(2 - 2/N)|+|(1-phi)-(2 - 2/N)|) + ∑ i, |residual a b i-(2 - 2/N)| := by
    simp_rw [hs]
    rw [σ.sum_comp (fun j => |flatValue a b j - (2 - 2/N)|), Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [flatValue, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  change (∑ i, |L i - (2 - 2/N)|)/2 < _
  rw [total, hN]
  have e : 2*((k:ℝ)+1)+1-1 = 2*((k:ℝ)+1) := by ring
  rw [e]
  exact small

/-- No constant larger than `(1+√5)/4` can multiply `n - |C|`, even with the additive term dropped. -/
theorem sharpLeading (c : ℝ) (hc : (1+Real.sqrt 5)/4 < c) :
    ∃ m : ℕ, 3 ≤ m ∧ (subStar m).IsTree ∧
      ∀ (L : Fin (2*m+1) → ℝ) (V : Fin (2*m+1) → Fin (2*m+1) → ℝ), ortho V →
        (∀ i a, ((subStar m).degree a : ℝ) * V i a - (∑ b ∈ (subStar m).neighborFinset a, V i b) =
          L i * V i a) →
        let N : ℝ := ((2*m+1 : ℕ) : ℝ)
        (∑ i, |L i - (∑ i, L i)/N|)/2 < (c - 1/N)*(N-1) := by
  have pos : 0 < c - (1+Real.sqrt 5)/4 := sub_pos.mpr hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1/(c - (1+Real.sqrt 5)/4))
  obtain ⟨m, h3, hm, tree, _, _, h⟩ := sharpTree 1 one_pos M
  refine ⟨m, h3, tree, fun L V rows eig => (h L V rows eig).trans_le ?_⟩
  have big : 1 ≤ (m:ℝ)*(c - (1+Real.sqrt 5)/4) := by
    have h1 := (div_lt_iff₀ pos).mp hM
    have h2 : (M:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hp := rangePhi.1
  have e : (1+phi)/2 = (1+Real.sqrt 5)/4 := by unfold phi; ring
  rw [e]
  push_cast
  nlinarith

end
end OAMD.CoreEnergy
