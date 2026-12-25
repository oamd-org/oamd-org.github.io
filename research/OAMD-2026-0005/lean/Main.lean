import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A sharp residue bound for three-value critical points in degree six

`hom x n` is the complete homogeneous symmetric polynomial of degree `n`
evaluated at the entries of the list `x`. The main results are
`sharpCriticalSix`, `equalitySix`, `sexticDescent`, `multiplierPos`,
`stationaryIff` and the combined statement `criticalSix`.
-/

/-! ## 1. Complete homogeneous polynomials of a list -/

namespace OAMD.Split
noncomputable section


/-- Horner evaluation: `horner u n t = u 0 * t^n + ... + u n`. -/
def horner (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => u 0
  | n+1, t => t * horner u n t + u (n+1)

/-- The derivative of `horner u n` in `t`, written as a recursion. -/
def formalD (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => horner u n t + t * formalD u n t

/-- Complete homogeneous symmetric polynomials of a list: `hom (z::x) n = z * hom (z::x) (n-1) + hom x n`. -/
def hom : List ℝ → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | z :: xs => fun n => horner (hom xs) n z

/-- `poly x 2 L t = h₅(t, x) - L t`. Its zeros are the values allowed at a critical point. -/
def poly (xs : List ℝ) (m : ℕ) (L t : ℝ) := horner (hom xs) (m+3) t - L*t

/-- The derivative of `poly x m L` at `t`. -/
def delta (xs : List ℝ) (m : ℕ) (L t : ℝ) := formalD (hom xs) (m+3) t - L

/-- Adding the entry `z`: `h(t,x) - h(z,x) = (t-z) h(t,z,x)`, one degree lower on the right. -/
theorem peel (xs : List ℝ) (z t : ℝ) (n : ℕ) :
    horner (hom xs) (n+1) t =
    (t-z)*horner (hom (z::xs)) n t + hom (z::xs) (n+1) := by
  induction n with
  | zero => simp only [horner,hom]; ring
  | succ n ih =>
    rw [horner,ih,horner]
    have hz : hom (z::xs) (n+1+1) = z*hom (z::xs) (n+1)+hom xs (n+1+1) := rfl
    rw [hz]
    ring

theorem peelD (xs : List ℝ) (z t : ℝ) (n : ℕ) :
    formalD (hom xs) (n+1) t =
    horner (hom (z::xs)) n t + (t-z)*formalD (hom (z::xs)) n t := by
  induction n with
  | zero => simp only [formalD,horner,hom]; ring
  | succ n ih =>
    rw [formalD,ih,peel xs z t n,horner,formalD]
    ring

variable {xs : List ℝ} {m : ℕ} {a b c L A C : ℝ}

/-! ## 2. Dividing by the three roots -/

/-- Three roots give `h₄(b,a,x) = L`, `H₃ = 0`, `H₄ = L` for the list enlarged by `a,b,c` (case `m = 2`). -/
theorem balances (ab : a < b) (bc : b < c)
    (ra : poly xs m L a = 0) (rb : poly xs m L b = 0) (rc : poly xs m L c = 0) :
    hom (b::a::xs) (m+2) = L ∧ hom (c::b::a::xs) (m+1) = 0 ∧
    hom (c::b::a::xs) (m+2) = L := by
  have step (t : ℝ) (at₁ : a < t) (rt : poly xs m L t = 0) :
      horner (hom (a::xs)) (m+2) t = L := by
    have pa : hom (a::xs) (m+3) - L*a = 0 := ra
    unfold poly at rt
    rw [peel xs a t (m+2)] at rt
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (t-a)*(horner (hom (a::xs)) (m+2) t-L) = 0 by
      linarith only [pa,rt])).resolve_left (sub_ne_zero.mpr at₁.ne')
  have hl : hom (b::a::xs) (m+2) = L := step b ab rb
  have hc := step c (ab.trans bc) rc
  rw [peel (a::xs) b c (m+1),hl] at hc
  have hz : hom (c::b::a::xs) (m+1) = 0 :=
    (mul_eq_zero.mp (show (c-b)*horner (hom (b::a::xs)) (m+1) c = 0 by
      linarith only [hc])).resolve_left (sub_ne_zero.mpr bc.ne')
  refine ⟨hl,hz,?_⟩
  change c*hom (c::b::a::xs) (m+1) + hom (b::a::xs) (m+2) = L
  rw [hz,hl,mul_zero,zero_add]

/-- The three slopes in factored form. -/
theorem rootSlopes (ab : a < b) (bc : b < c)
    (ra : poly xs m L a = 0) (rb : poly xs m L b = 0) (rc : poly xs m L c = 0) :
    delta xs m L a = (a-b)*(a-c)*hom (a::c::b::a::xs) m ∧
    delta xs m L b = (b-a)*(b-c)*hom (b::c::b::a::xs) m ∧
    delta xs m L c = (c-a)*(c-b)*hom (c::c::b::a::xs) m := by
  obtain ⟨hl,hz,_⟩ := balances ab bc ra rb rc
  have rule (t : ℝ) :
      delta xs m L t =
      ((t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b))*hom (t::c::b::a::xs) m +
      (t-a)*(t-b)*(t-c)*formalD (hom (c::b::a::xs)) m t := by
    unfold delta
    rw [peelD xs a t (m+2),peelD (a::xs) b t (m+1),peelD (b::a::xs) c t m,
        peel (a::xs) b t (m+1),peel (b::a::xs) c t m,hl,hz,
        show hom (t::c::b::a::xs) m = horner (hom (c::b::a::xs)) m t from rfl]
    ring
  rw [rule a,rule b,rule c]
  simp only [sub_self,mul_zero,zero_mul,zero_add,add_zero,and_self]

/-! ## 3. Block sums and the marked-variable identity -/

/-- The sum of `f` over the entries of a list. -/
def tally (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | z::xs => f z + tally f xs

/-- The list has `A` entries `a`, one entry `b` and `C` entries `c`, expressed by sums of all functions. -/
def blocks (xs : List ℝ) (a b c A C : ℝ) :=
  ∀ f : ℝ → ℝ, tally f xs = A*f a + f b + C*f c

def term (ys : List ℝ) (n : ℕ) (t : ℝ) := t * horner (hom ys) n t

theorem insertSum (xs ys : List ℝ) (z : ℝ) (n : ℕ) :
    tally (term (z::ys) (n+1)) xs =
    tally (term ys (n+1)) xs + z*tally (term (z::ys) n) xs := by
  induction xs with
  | nil => simp only [tally,mul_zero,add_zero]
  | cons t xs ih =>
    simp only [tally,ih]
    unfold term
    rw [peel ys z t n,show horner (hom (z::ys)) (n+1) t =
      t * horner (hom (z::ys)) n t + hom (z::ys) (n+1) from rfl]
    ring

/-- `Σ z h_n(z, x) = (n+1) h_{n+1}(x)`, the sum running over the entries of `x`. -/
theorem eulerSum (xs : List ℝ) (n : ℕ) :
    tally (term xs n) xs = ((n:ℝ)+1)*hom xs (n+1) := by
  induction xs generalizing n with
  | nil => simp [tally,hom]
  | cons z xs ih =>
    induction n with
    | zero =>
      have one : hom (z::xs) 1 = z*hom xs 0 + hom xs 1 := rfl
      have eq : term (z::xs) 0 = term xs 0 := rfl
      rw [tally,eq,ih,one]
      simp only [term,horner,Nat.cast_zero]
      ring
    | succ n prev =>
      rw [tally] at prev
      rw [tally,insertSum,ih]
      have h : hom (z::xs) (n+1+1) = z*hom (z::xs) (n+1) + hom xs (n+1+1) := rfl
      have s : term (z::xs) (n+1) z =
          z*(term (z::xs) n z + hom (z::xs) (n+1)) := rfl
      rw [h,s,Nat.cast_succ]
      linarith only [congrArg (fun v => z*v) prev]

theorem repeated (xs : List ℝ) (z : ℝ) (n : ℕ) :
    formalD (hom xs) (n+1) z = horner (hom (z::xs)) n z := by
  rw [peelD xs z z n,sub_self,zero_mul,add_zero]

end
end OAMD.Split

/-! ## 4. The moment theorem for three real nodes and real weights at least two -/

namespace OAMD.Sextic
noncomputable section

/-- The positive quadratic `z² + u z + v` with `2v = P + u²`. -/
def Q (P u z : ℝ) := (P + z^2 + (z+u)^2)/2

def D (P u a b c : ℝ) := (a-b)*(a-c)*Q P u a

def residues (P u a b c : ℝ) :=
  1 / D P u a b c + 1 / D P u b c a + 1 / D P u c a b

variable {P u a b c L : ℝ}

theorem qpos (hp : 0 < P) (u z : ℝ) : 0 < Q P u z := by
  unfold Q; positivity

theorem divided (hp : 0 < P) (u : ℝ) (hab : a < b) (hbc : b < c) :
    residues P u a b c =
      ((a+b+c+u)^2-P-(a^2+b^2+c^2))/(2*Q P u a*Q P u b*Q P u c) := by
  have hac := hab.trans hbc
  have ha := qpos hp u a
  have hb := qpos hp u b
  have hc := qpos hp u c
  have h1 := sub_ne_zero.mpr hab.ne
  have h2 := sub_ne_zero.mpr hac.ne
  have h3 := sub_ne_zero.mpr hbc.ne
  unfold residues D
  rw [show b-a = -(a-b) by ring,show c-a = -(a-c) by ring,show c-b = -(b-c) by ring]
  field_simp
  unfold Q
  ring

variable {v U V W N s t p : ℝ}

/-- The bounds `u² < P` and `ab+bc+ca ≤ P/2`. -/
theorem smallMean (hU : 2 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W)
    (hp : P = U*a^2 + V*b^2 + W*c^2) (pv : 0 < P)
    (hv : 2*v = P+u^2)
    (h3 : U*a^3 + V*b^3 + W*c^3 = -u*(P+v)) :
    u^2 < P ∧ a*b+b*c+c*a ≤ P/2 := by
  have hu := mul_nonneg (sub_nonneg.mpr hU) (sq_nonneg a)
  have hm := mul_nonneg (sub_nonneg.mpr hV) (sq_nonneg b)
  have hw := mul_nonneg (sub_nonneg.mpr hW) (sq_nonneg c)
  have h : 2*(a^2+b^2+c^2) ≤ P := by linarith only [hu,hm,hw,hp]
  refine ⟨?_,by linarith only [h,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]⟩
  by_contra! he
  have va : 0 < v := by linarith only [hv,pv,sq_nonneg u]
  have aux (z r : ℝ) (hz : z^2 ≤ P) (hr : 2 ≤ r) :
      0 ≤ r*z^2*(u^2+u*z) := by
    have hh : 0 ≤ u^2+u*z := by linarith only [sq_nonneg (u+z),he,hz]
    exact mul_nonneg (mul_nonneg (by linarith only [hr]) (sq_nonneg z)) hh
  have ha := aux a U (by linarith only [h,pv,sq_nonneg b,sq_nonneg c]) hU
  have hb := aux b V (by linarith only [h,pv,sq_nonneg a,sq_nonneg c]) hV
  have hc := aux c W (by linarith only [h,pv,sq_nonneg a,sq_nonneg b]) hW
  linarith only [ha,hb,hc,congrArg (fun x : ℝ => u*x) h3,
    congrArg (fun x : ℝ => u^2*x) hp,mul_pos (lt_of_lt_of_le pv he) va]

/-- The sign of the gap: `p T ≥ 0`, with equality only for `p = 0`. -/
theorem signFactor (hn : 0 < N) (hl : 0 < L) (hp : 0 < P)
    (hv : 2*v = P+u^2) (hu : u^2 < P) (ht : t ≤ P/2)
    (hbal : s*P-t*u+N*p = -u*(P+v))
    (hex : (s-u)*L = (N+2)*p*v) :
    let T := u*(u^2+s*u+t-v)-((s+u)*v-p)
    0 ≤ p*T ∧ (p*T = 0 ↔ p = 0) := by
  let T := u*(u^2+s*u+t-v)-((s+u)*v-p)
  let H := 5*v-2*u^2-t
  have vp : 0 < v := by linarith only [hv,hp,sq_nonneg u]
  have hh : 0 < H := by unfold H; linarith only [hv,ht,hp,sq_nonneg u]
  have te : T = (u+s)*v+(N+1)*p := by
    unfold T
    linarith only [hbal,congrArg (fun x : ℝ => (u+s)*x) hv]
  have bal : u*H+(s-u)*P+N*p = 0 := by
    unfold H
    linarith only [hbal,congrArg (fun x : ℝ => 2*u*x) hv]
  have pos : 0 < (N+1)*H-2*N*v := by
    have hi : 0 < H-2*v := by unfold H; linarith only [hv,hp,hu,ht]
    linarith only [mul_pos hn hi,hh]
  have rem : 0 ≤ H-2*P := by unfold H; linarith only [hv,ht,sq_nonneg u]
  have eq : T*H = p*((N+1)*H-2*N*v)+(s-u)*v*(H-2*P) := by
    rw [te]
    linarith only [congrArg (fun x : ℝ => 2*v*x) bal]
  change 0 ≤ p*T ∧ (p*T = 0 ↔ p = 0)
  by_cases h : p = 0
  · simp [h]
  have sq := sq_pos_of_ne_zero h
  have aux : 0 < p*(s-u) := pos_of_mul_pos_left
    (show 0 < p*(s-u)*L by
      rw [mul_assoc,hex]
      nlinarith only [mul_pos (mul_pos sq (show 0 < N+2 by linarith only [hn])) vp]) hl.le
  have strict : 0 < p*T := pos_of_mul_pos_left (show 0 < p*T*H by
    rw [mul_assoc,eq]
    linarith only [mul_pos sq pos,mul_nonneg (mul_pos aux vp).le rem]) hh.le
  exact ⟨strict.le,iff_of_false strict.ne' h⟩

def mass (U V W a b c : ℝ) (f : ℝ → ℝ) := U*f a + V*f b + W*f c

/-- The moment theorem: any three ordered real nodes, any real weights at least two. -/
theorem interpolateSix (hU : 2 ≤ U) (hV : 2 ≤ V) (hW : 2 ≤ W)
    (ab : a < b) (bc : b < c) (hl : 0 < L)
    (h1 : u = U*a+V*b+W*c) (h2 : P = U*a^2+V*b^2+W*c^2)
    (m1 : mass U V W a b c (fun z => z*Q P u z) = 0)
    (m2 : mass U V W a b c (fun z => z^2*Q P u z) = 4*L)
    (m3 : mass U V W a b c (fun z => z^3*Q P u z) = (5*(a+b+c)-u)*L) :
    -1/2 ≤ L*residues P u a b c ∧
      (L*residues P u a b c = -1/2 ↔ a*b*c = 0) := by
  let N := U+V+W
  let s := a+b+c
  let t := a*b+b*c+c*a
  let p := a*b*c
  let v := (P+u^2)/2
  have hv : 2*v = P+u^2 := by unfold v; ring
  have hn : 0 < N := by unfold N; linarith only [hU,hV,hW]
  have hp : 0 < P := by
    linarith only [h2,mul_nonneg (sub_nonneg.mpr hU) (sq_nonneg a),
      mul_nonneg (sub_nonneg.mpr hV) (sq_nonneg b),
      mul_nonneg (sub_nonneg.mpr hW) (sq_nonneg c),
      sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne),sq_nonneg (a+b),sq_nonneg c]
  have q (z : ℝ) : Q P u z = z^2+u*z+v := by unfold Q v; ring
  have m0 : mass U V W a b c (Q P u) = (N+2)*v := by
    unfold mass N
    rw [q,q,q]
    linarith only [h2,hv,congrArg (fun x : ℝ => u*x) h1]
  have h3 : U*a^3+V*b^3+W*c^3 = -u*(P+v) := by
    unfold mass at m1
    simp only [q] at m1
    linarith only [m1,congrArg (fun x : ℝ => u*x) h2,congrArg (fun x : ℝ => v*x) h1]
  have bal : s*P-t*u+N*p = -u*(P+v) := by
    rw [← h3]
    unfold s t p N
    linarith only [congrArg (fun x : ℝ => (a+b+c)*x) h2,
      congrArg (fun x : ℝ => (a*b+b*c+c*a)*x) h1]
  have ex : (s-u)*L = (N+2)*p*v := by
    unfold mass at m0 m1 m2 m3
    unfold s p
    linarith only [m3,congrArg (fun x : ℝ => (a+b+c)*x) m2,
      congrArg (fun x : ℝ => (a*b+b*c+c*a)*x) m1,
      congrArg (fun x : ℝ => (a*b*c)*x) m0]
  obtain ⟨hu,ht⟩ := smallMean hU hV hW h2 hp hv h3
  let D := u^2+s*u+t-v
  let T := u*D-((s+u)*v-p)
  let J := T-(s+u)*D
  let K := Q P u b * Q P u c-D*a^2-J*a
  let B := Q P u a * Q P u b * Q P u c
  have bp : 0 < B := mul_pos (mul_pos (qpos hp u a) (qpos hp u b)) (qpos hp u c)
  have interp : 4*L*D+(N+2)*v*K=N*B := by
    have ha : D*a^2+J*a+K = Q P u b*Q P u c := by unfold K; ring
    have hb : D*b^2+J*b+K = Q P u a*Q P u c := by
      unfold K J T D s p t
      rw [q,q,q]
      ring
    have hc : D*c^2+J*c+K = Q P u a*Q P u b := by
      unfold K J T D s p t
      rw [q,q,q]
      ring
    unfold mass at m0 m1 m2
    unfold B
    have en : N=U+V+W := rfl
    linarith only [congrArg (fun x : ℝ => D*x) m2,congrArg (fun x : ℝ => J*x) m1,
      congrArg (fun x : ℝ => K*x) m0,congrArg (fun x : ℝ => U*Q P u a*x) ha,
      congrArg (fun x : ℝ => V*Q P u b*x) hb,congrArg (fun x : ℝ => W*Q P u c*x) hc,
      congrArg (fun x : ℝ => x*Q P u a*Q P u b*Q P u c) en]
  have const : B-v*K = p*T := by
    unfold B K J T D s t p
    rw [q,q,q]
    ring
  have ratio : residues P u a b c = D/B := by
    rw [divided hp u ab bc]
    have num : (a+b+c+u)^2-P-(a^2+b^2+c^2) = 2*D := by
      unfold D s t v
      ring
    rw [num,show 2*Q P u a*Q P u b*Q P u c = 2*B by unfold B; ring]
    exact mul_div_mul_left D B (by norm_num)
  have eq : (L*residues P u a b c+1/2)*(4*B) = (N+2)*(p*T) := by
    rw [ratio,← const]
    have cancel := div_mul_cancel₀ D bp.ne'
    linarith only [interp,congrArg (fun x : ℝ => 4*L*x) cancel]
  have cert : 0 ≤ p*T ∧ (p*T = 0 ↔ p = 0) :=
    signFactor hn hl hp hv hu ht bal ex
  have pn : 0 < N+2 := by linarith only [hn]
  have pb : 0 < 4*B := by positivity
  have ge : 0 ≤ L*residues P u a b c+1/2 := nonneg_of_mul_nonneg_left
    (eq.symm ▸ mul_nonneg pn.le cert.1 : 0 ≤ (L*residues P u a b c+1/2)*(4*B)) pb
  refine ⟨by linarith only [ge],?_⟩
  change L*residues P u a b c = -1/2 ↔ p = 0
  rw [← cert.2]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show (N+2)*(p*T) = 0 by rw [← eq,h]; ring)).resolve_left pn.ne'
  · intro h
    have z := (mul_eq_zero.mp (show (L*residues P u a b c+1/2)*(4*B) = 0 by
      rw [eq,h,mul_zero])).resolve_right pb.ne'
    linarith only [z]

end
end OAMD.Sextic

/-! ## 5. The sharp residue bound for lists -/

namespace OAMD.Split
noncomputable section
open OAMD.Sextic

/-- The sharp residue bound from the three root equations. -/
theorem sharpCriticalSix {xs : List ℝ} {a b c A C L : ℝ}
    (freq : blocks xs a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C)
    (ab : a < b) (bc : b < c) (hl : 0 < L)
    (ra : poly xs 2 L a = 0) (rb : poly xs 2 L b = 0) (rc : poly xs 2 L c = 0) :
    let R := 1/delta xs 2 L a + 1/delta xs 2 L b + 1/delta xs 2 L c;
    -1/2 ≤ L*R ∧ (L*R = -1/2 ↔ a*b*c = 0) := by
  let y := c::b::a::xs
  let u := (A+1)*a+2*b+(C+1)*c
  let P := (A+1)*a^2+2*b^2+(C+1)*c^2
  obtain ⟨hba,hz,hy⟩ := balances ab bc ra rb rc
  have h3 : hom y 3 = 0 := hz
  have h4 : hom y 4 = L := hy
  have h5 : hom y 5 = (a+b+c)*L := by
    have ha : hom (a::xs) 5 = L*a := sub_eq_zero.mp ra
    change c*hom y 4 + (b*hom (b::a::xs) 4 + hom (a::xs) 5) = _
    rw [h4,ha,show hom (b::a::xs) 4 = L from hba]
    ring
  have h0 : hom y 0 = 1 := by
    have gen (ys : List ℝ) : hom ys 0 = 1 := by
      induction ys with
      | nil => rfl
      | cons z zs ih => exact ih
    exact gen y
  have sums (n : ℕ) : mass (A+1) 2 (C+1) a b c (term y n) =
      ((n:ℝ)+1)*hom y (n+1) := by
    rw [← eulerSum]
    change _ = term y n c + (term y n b + (term y n a + tally (term y n) xs))
    rw [freq]
    unfold mass
    ring
  have h1 : hom y 1 = u := by
    have h := sums 0
    simp only [mass,term,horner,h0,Nat.cast_zero,mul_one,zero_add,one_mul] at h
    exact h.symm
  have h2 : 2*hom y 2 = P+u^2 := by
    have h := sums 1
    norm_num [mass,term,horner,h0,h1] at h
    unfold P
    linarith only [h,show u^2 = ((A+1)*a+2*b+(C+1)*c)*u by
      change u^2 = u*u
      ring]
  have q (z : ℝ) : horner (hom y) 2 z = Q P u z := by
    change z*(z*hom y 0 + hom y 1)+hom y 2 = _
    rw [h0,h1]
    unfold Q
    linarith only [h2]
  have m1 : mass (A+1) 2 (C+1) a b c (fun z => z*Q P u z) = 0 := by
    have h := sums 2
    simp only [mass,term,q,h3,mul_zero] at h
    exact h
  have m2 : mass (A+1) 2 (C+1) a b c (fun z => z^2*Q P u z) = 4*L := by
    have h := sums 3
    have r (z : ℝ) : term y 3 z = z^2*Q P u z := by
      change z*(z*horner (hom y) 2 z+hom y 3) = _
      rw [h3,q]
      ring
    norm_num only [mass,r,h4,Nat.cast_ofNat] at h
    unfold mass
    linarith only [h]
  have m3 : mass (A+1) 2 (C+1) a b c (fun z => z^3*Q P u z) = (5*(a+b+c)-u)*L := by
    have h := sums 4
    have r (z : ℝ) : term y 4 z = z*L+z^3*Q P u z := by
      change z*(z*(z*horner (hom y) 2 z+hom y 3)+hom y 4) = _
      rw [h3,h4,q]
      ring
    norm_num only [mass,r,h5,Nat.cast_ofNat] at h
    unfold mass u
    linarith only [h]
  have cert := interpolateSix (U:=A+1) (V:=2) (W:=C+1) (u:=u) (P:=P) (by linarith only [wa]) (by norm_num)
    (by linarith only [wc]) ab bc hl rfl rfl m1 m2 m3
  obtain ⟨da,db,dc⟩ := rootSlopes ab bc ra rb rc
  have q' (z : ℝ) : hom (z::c::b::a::xs) 2 = Q P u z := q z
  simp only [da,db,dc,q']
  unfold residues D at cert
  rw [mul_comm (b-a) (b-c)]
  exact cert

/-! ## 6. The determinant factor and a negative tangent direction -/

/-- The Hessian form on vectors that are constant on blocks, in terms of block sums. -/
def form (D E F L u v w : ℝ) := D*u^2 + E*v^2 + F*w^2 + L*(u+v+w)^2

def middle (D F L : ℝ) := 1 + L/D + L/F

variable {D E F L K a b c A C : ℝ}

theorem descent (hd : 0 < D) (he : E < 0) (hf : 0 < F) (hl : 0 < L)
    (det : 0 < 1 + L/D + L/E + L/F) :
    form D E F L (-(L/D)) (middle D F L) (-(L/F)) < 0 := by
  have hu : D*(L/D) = L := mul_div_cancel₀ _ hd.ne'
  have hv : E*(L/E) = L := mul_div_cancel₀ _ he.ne
  have hw : F*(L/F) = L := mul_div_cancel₀ _ hf.ne'
  have mv : 0 < middle D F L := by unfold middle; positivity
  have id : form D E F L (-(L/D)) (middle D F L) (-(L/F)) =
      E * middle D F L * (1 + L/D + L/E + L/F) := by
    unfold form middle
    linarith only [congrArg (fun z => z*(L/D)) hu,congrArg (fun z => z*(L/F)) hw,
      congrArg (fun z => z*(1+L/D+L/F)) hv]
  rw [id]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he mv) det

structure Radial (D E F L K a b c A C : ℝ) : Prop where
  unit : A*a^2+b^2+C*c^2 = 1
  left : D*(A*a)+L*(A*a+b+C*c) = K*a
  mid : E*b+L*(A*a+b+C*c) = K*b
  right : F*(C*c)+L*(A*a+b+C*c) = K*c

theorem project (r : Radial D E F L K a b c A C) (hk : 0 < K)
    {u v w : ℝ} (neg : form D E F L u v w < 0) :
    let t := a*u+b*v+c*w
    a*(u-t*(A*a))+b*(v-t*b)+c*(w-t*(C*c)) = 0 ∧
    form D E F L (u-t*(A*a)) (v-t*b) (w-t*(C*c)) < 0 := by
  let t := a*u+b*v+c*w
  have dot : a*(u-t*(A*a))+b*(v-t*b)+c*(w-t*(C*c)) = 0 := by
    have e : a*u+b*v+c*w=t := rfl
    linarith only [e,congrArg (fun z => z*t) r.unit]
  refine ⟨dot,?_⟩
  have same : form D E F L (u-t*(A*a)) (v-t*b) (w-t*(C*c)) =
      form D E F L u v w - K*t^2 := by
    unfold form
    have e : a*u+b*v+c*w=t := rfl
    linarith only [congrArg (fun z => z*(2*u-t*(A*a))*t) r.left,
      congrArg (fun z => z*(2*v-t*b)*t) r.mid,congrArg (fun z => z*(2*w-t*(C*c))*t) r.right,
      congrArg (fun z => z*(K*t)) dot,congrArg (fun z => z*(K*t)) e]
  exact same.trans_lt (lt_of_le_of_lt (sub_le_self _ (mul_nonneg hk.le (sq_nonneg t))) neg)

/-- The diagonal coefficient `(w+1) d / w` of a block of size `w`. -/
def outer (w d : ℝ) := (w+1)*d/w

variable {xs : List ℝ} {m : ℕ} {z t : ℝ}

theorem distinctTerm (neq : t ≠ z) (rz : poly xs m L z = 0) (rt : poly xs m L t = 0) :
    term (z::xs) (m+2) t = t*L := by
  have pz : hom (z::xs) (m+3) - L*z = 0 := rz
  unfold poly at rt
  rw [peel xs z t (m+2)] at rt
  have h := (mul_eq_zero.mp (show (t-z)*(horner (hom (z::xs)) (m+2) t-L) = 0 by
      linarith only [pz,rt])).resolve_left (sub_ne_zero.mpr neq)
  unfold term
  rw [sub_eq_zero.mp h]

theorem sameTerm (xs : List ℝ) (m : ℕ) (L z : ℝ) :
    term (z::xs) (m+2) z = z*(delta xs m L z+L) := by
  unfold term delta
  rw [repeated xs z (m+2),sub_add_cancel]

theorem radialLaw (freq : blocks xs a b c A C) (unit : A*a^2+b^2+C*c^2 = 1)
    (ab : a < b) (bc : b < c) (wa : 1 ≤ A) (wc : 1 ≤ C)
    (ra : poly xs m L a = 0) (rb : poly xs m L b = 0) (rc : poly xs m L c = 0) :
    Radial (outer A (delta xs m L a)) (2*delta xs m L b) (outer C (delta xs m L c))
      L (((m:ℝ)+2)*L) a b c A C := by
  have law (t : ℝ) (rt : poly xs m L t = 0) :
      term (t::xs) (m+2) t + (A * term (t::xs) (m+2) a +
        term (t::xs) (m+2) b + C * term (t::xs) (m+2) c) = ((m:ℝ)+3)*(L*t) := by
    have h := eulerSum (t::xs) (m+2)
    have e : hom (t::xs) (m+2+1) = L*t := sub_eq_zero.mp rt
    rw [tally,freq,e] at h
    norm_num only [Nat.cast_add,Nat.cast_ofNat] at h
    linarith only [h]
  have ac := ab.trans bc
  have ap : 0 < A := lt_of_lt_of_le zero_lt_one wa
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one wc
  refine ⟨unit,?_,?_,?_⟩
  · have h := law a ra
    rw [sameTerm xs m L a,distinctTerm ab.ne' ra rb,distinctTerm ac.ne' ra rc] at h
    unfold outer
    rw [← mul_assoc,div_mul_cancel₀ _ ap.ne']
    linarith only [h]
  · have h := law b rb
    rw [sameTerm xs m L b,distinctTerm ab.ne rb ra,distinctTerm bc.ne' rb rc] at h
    linarith only [h]
  · have h := law c rc
    rw [sameTerm xs m L c,distinctTerm ac.ne rc ra,distinctTerm bc.ne rc rb] at h
    unfold outer
    rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']
    linarith only [h]

theorem upperHalf {w d L : ℝ} (hw : 1 ≤ w) (hd : 0 < d) (hl : 0 < L) :
    (L*(1/d))/2 ≤ L/outer w d := by
  have wp : 0 < w := by linarith
  unfold outer
  field_simp
  nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hw)]

/-- Signs of the slopes, the bound `3/4` and a negative tangent direction. -/
theorem sexticDescent {x : List ℝ} {a b c A C L : ℝ}
    (freq : blocks x a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C) (ab : a < b) (bc : b < c)
    (hl : 0 < L) (ha : poly x 2 L a = 0) (hb : poly x 2 L b = 0) (hc : poly x 2 L c = 0) :
    let D := outer A (delta x 2 L a)
    let E := 2*delta x 2 L b
    let F := outer C (delta x 2 L c)
    0 < D ∧ E < 0 ∧ 0 < F ∧ 3/4 ≤ 1+L/D+L/E+L/F ∧
    (A*a^2+b^2+C*c^2 = 1 → ∃ u v w : ℝ, a*u+b*v+c*w = 0 ∧ form D E F L u v w < 0) := by
  intro D E F
  have one (w : List ℝ) : hom w 0 = 1 := by
    induction w with
    | nil => rfl
    | cons _ _ h => exact h
  have spread (w : List ℝ) : 0 ≤ 2*hom w 2 - (hom w 1)^2 := by
    induction w with
    | nil => norm_num [hom]
    | cons z w h =>
      change 0 ≤ 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2
      rw [one]
      linarith [sq_nonneg z]
  have sp : 0 < 2*hom (c::b::a::x) 2 - (hom (c::b::a::x) 1)^2 := by
    have h := spread x
    have pp : 0 < a^2+b^2+c^2 := by
      by_cases hz : a = 0
      · have : 0 < b := by linarith
        positivity
      · positivity
    norm_num [hom,horner,one]
    linarith
  have q (z : ℝ) : 0 < hom (z::c::b::a::x) 2 := by
    let y := c::b::a::x
    change 0 < z*(z*hom y 0+hom y 1)+hom y 2
    rw [one]
    change 0 < 2*hom y 2 - (hom y 1)^2 at sp
    linarith only [sp,sq_nonneg z,sq_nonneg (z+hom y 1)]
  have ac := ab.trans bc
  obtain ⟨da,db,dc⟩ := rootSlopes ab bc ha hb hc
  have pa : 0 < delta x 2 L a := by
    rw [da]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr ac)) (q a)
  have pb : delta x 2 L b < 0 := by
    rw [db]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr bc)) (q b)
  have pc : 0 < delta x 2 L c := by
    rw [dc]
    exact mul_pos (mul_pos (sub_pos.mpr ac) (sub_pos.mpr bc)) (q c)
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  have hd : 0 < D := by unfold D outer; positivity
  have he : E < 0 := mul_neg_of_pos_of_neg (by norm_num) pb
  have hf : 0 < F := by unfold F outer; positivity
  have res := (sharpCriticalSix freq wa wc ab bc hl ha hb hc).1
  have mid : L/E = (L*(1/delta x 2 L b))/2 := by unfold E; ring
  have det : 3/4 ≤ 1+L/D+L/E+L/F := by
    unfold D F
    rw [mid]
    linarith only [res,upperHalf wa pa hl,upperHalf wc pc hl]
  refine ⟨hd,he,hf,det,fun unit => ?_⟩
  have law := radialLaw freq unit ab bc wa wc ha hb hc
  have hk : 0 < (((2:ℕ):ℝ)+2)*L := by positivity
  exact ⟨_,_,_,project law hk (descent hd he hf hl (by linarith : 0 < 1+L/D+L/E+L/F))⟩

/-! ## 7. The equality cases -/

/-- If one node is zero then the configuration is symmetric. -/
theorem zeroRigidity {x : List ℝ} {a b c A C L : ℝ}
    (f : blocks x a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C)
    (ab : a < b) (bc : b < c) (hl : 0 < L)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0)
    (zero : a*b*c = 0) : b = 0 ∧ a+c = 0 ∧ A = C := by
  have r0 : poly x 2 L 0 = 0 := by
    rcases mul_eq_zero.mp zero with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact h ▸ ra
      · exact h ▸ rb
    · exact h ▸ rc
  have h5 : hom x 5 = 0 := by
    change 0 * horner (hom x) 4 0 + hom x 5 - L * 0 = 0 at r0
    simpa using r0
  have marked (t : ℝ) (rt : poly x 2 L t = 0) : term x 4 t = L*t := by
    change term x 4 t + hom x 5 - L*t = 0 at rt
    rw [h5,add_zero] at rt
    exact sub_eq_zero.mp rt
  have sums (n : ℕ) := eulerSum x n
  have e := sums 4
  rw [f,marked a ra,marked b rb,marked c rc] at e
  norm_num [h5] at e
  have mean : A*a+b+C*c = 0 :=
    (mul_eq_zero.mp (show L*(A*a+b+C*c) = 0 by linarith only [e])).resolve_left hl.ne'
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  have mid : b = 0 := by
    rcases mul_eq_zero.mp zero with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rw [h] at mean
        linarith only [mean,show 0 < b by linarith,mul_pos cp (show 0 < c by linarith)]
      · exact h
    · rw [h] at mean
      linarith only [mean,show b < 0 by linarith,mul_neg_of_pos_of_neg ap (show a < 0 by linarith)]
  subst b
  have one : hom x 0 = 1 := by
    have base (y : List ℝ) : hom y 0 = 1 := by
      induction y with
      | nil => rfl
      | cons _ _ ih => exact ih
    exact base x
  have e0 := sums 0
  have e1 := sums 1
  have e2 := sums 2
  rw [f] at e0 e1 e2
  norm_num [term,horner,one] at e0 e1 e2
  have h1 : hom x 1 = 0 := by linarith only [e0,mean]
  rw [h1] at e1 e2
  have h2 : 0 < hom x 2 := by
    linarith only [e1,mul_pos ap (sq_pos_of_ne_zero ab.ne),mul_nonneg cp.le (sq_nonneg c)]
  have h3 : 3*hom x 3 = (a+c)*(2*hom x 2) := by
    linarith only [e2, congrArg (fun z => (a+c)*z) e1,
      congrArg (fun z => (hom x 2-a*c)*z) mean]
  have aug : hom (c::0::a::x) 3 = 0 := (balances ab bc ra rb rc).2.1
  norm_num [hom,horner,one,h1] at aug
  have pos : 0 < 5*hom x 2 + 3*(a^2+c^2) := by positivity
  have symm : a+c = 0 :=
    (mul_eq_zero.mp (show (a+c)*(5*hom x 2 + 3*(a^2+c^2)) = 0 by
      linarith only [aug,h3])).resolve_right pos.ne'
  refine ⟨rfl,symm,sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (show (A-C)*a = 0 by
    linarith only [mean,congrArg (fun z => C*z) symm])).resolve_right ab.ne

theorem outerGapSix {w d L : ℝ} (hw : 1 ≤ w) (hd : 0 < outer w d) (hl : 0 < L) :
    L*(1/d)/2 ≤ L/outer w d ∧ (L/outer w d = L*(1/d)/2 ↔ w = 1) := by
  have pw : 0 < w := by linarith
  have pd : 0 < d := by
    have h := (div_pos_iff_of_pos_right pw).mp hd
    exact pos_of_mul_pos_right h (by linarith : 0 ≤ w+1)
  refine ⟨upperHalf hw pd hl, ?_⟩
  unfold outer
  constructor
  · intro h
    field_simp at h
    linarith only [h]
  · intro h
    rw [h]
    ring

/-- Both equality cases. -/
theorem equalitySix {x : List ℝ} {a b c A C L : ℝ}
    (f : blocks x a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C)
    (ab : a < b) (bc : b < c) (hl : 0 < L)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0) :
    let da := delta x 2 L a
    let db := delta x 2 L b
    let dc := delta x 2 L c
    (L*(1/da+1/db+1/dc) = -1/2 ↔ b = 0 ∧ a+c = 0 ∧ A = C) ∧
    (1+L/outer A da+L/(2*db)+L/outer C dc = 3/4 ↔
      b = 0 ∧ a+c = 0 ∧ A = 1 ∧ C = 1) := by
  intro da db dc
  obtain ⟨low,eq⟩ := sharpCriticalSix f wa wc ab bc hl ra rb rc
  have iffR : L*(1/da+1/db+1/dc) = -1/2 ↔ b = 0 ∧ a+c = 0 ∧ A = C :=
    eq.trans ⟨zeroRigidity f wa wc ab bc hl ra rb rc,fun h => by rw [h.1,mul_zero,zero_mul]⟩
  obtain ⟨pa,_,pc,_⟩ := sexticDescent f wa wc ab bc hl ra rb rc
  obtain ⟨la,ea⟩ := outerGapSix wa pa hl
  obtain ⟨lc,ec⟩ := outerGapSix wc pc hl
  have mid : L/(2*db) = L*(1/db)/2 := by ring
  change -1/2 ≤ L*(1/da+1/db+1/dc) at low
  change L*(1/da)/2 ≤ L/outer A da at la
  change L*(1/dc)/2 ≤ L/outer C dc at lc
  refine ⟨iffR, ?_⟩
  rw [mid]
  constructor
  · intro h
    have r := iffR.mp (by linarith only [h,la,lc,low])
    refine ⟨r.1,r.2.1,ea.mp ?_,ec.mp ?_⟩
    · change L/outer A da = L*(1/da)/2
      linarith only [h,la,lc,low]
    · change L/outer C dc = L*(1/dc)/2
      linarith only [h,la,lc,low]
  · rintro ⟨hb,hs,ha,hc⟩
    have r := iffR.mpr ⟨hb,hs,ha.trans hc.symm⟩
    have xa : L/outer A da = L*(1/da)/2 := ea.mpr ha
    have xc : L/outer C dc = L*(1/dc)/2 := ec.mpr hc
    linarith only [r,xa,xc]

/-! ## 8. Critical points on the sphere and the three root equations -/

theorem swapH (a b : ℝ) (w : List ℝ) :
    hom (a::b::w) = hom (b::a::w) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    change a*hom (a::b::w) i + (b*hom (b::w) i + hom w (i+1)) =
      b*hom (b::a::w) i + (a*hom (a::w) i + hom w (i+1))
    cases i with
    | zero =>
      change a*hom w 0 + (b*hom w 0 + hom w 1) = b*hom w 0 + (a*hom w 0 + hom w 1)
      ring
    | succ i =>
      rw [← ih]
      have p : hom (a::w) (i+1) = (a-b)*hom (a::b::w) i + hom (b::w) (i+1) := peel w b a i
      change a*(a*hom (a::b::w) i + hom (b::w) (i+1)) + _ =
        b*(a*hom (a::b::w) i + hom (b::w) (i+1)) + _
      rw [p]
      ring

/-- The three root equations. -/
def Rows (x : List ℝ) (a b c L : ℝ) :=
  hom (a::x) 5 = L*a ∧ hom (b::x) 5 = L*b ∧ hom (c::x) 5 = L*c

abbrev PathData := List (ℝ × ℝ)

def base (w : PathData) := w.map Prod.fst

def line (w : PathData) (t : ℝ) := w.map (fun p => p.1 + t*p.2)

def dotV (w : PathData) (f : ℝ → ℝ) := (w.map (fun p => p.2 * f p.1)).sum

def mark (x : List ℝ) (n : ℕ) (z : ℝ) := hom (z::x) n

theorem zeroLine (w : PathData) : line w 0 = base w := by
  simp [line,base]

theorem dotStep (w : PathData) (a : ℝ) (x : List ℝ) (n : ℕ) :
    dotV w (mark (a::x) (n+1)) =
    a * dotV w (mark (a::x) n) + dotV w (mark x (n+1)) := by
  have step (z : ℝ) : mark (a::x) (n+1) z =
      a * mark (a::x) n z + mark x (n+1) z := by
    unfold mark
    rw [swapH z a]
    rfl
  induction w with
  | nil => simp [dotV]
  | cons p w ih =>
    simp only [dotV,List.map_cons,List.sum_cons] at ih ⊢
    rw [step,ih]
    ring

theorem start (x : List ℝ) : hom x 0 = 1 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The derivative of `h_{n+1}` along a line with an arbitrary velocity at every entry. -/
theorem velocity (w : PathData) (n : ℕ) :
    HasDerivAt (fun t => hom (line w t) (n+1)) (dotV w (mark (base w) n)) 0 := by
  induction w generalizing n with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0
    exact hasDerivAt_const _ _
  | cons p w tail =>
    have hp : HasDerivAt (fun t : ℝ => p.1 + t*p.2) p.2 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const p.2).const_add p.1)
    induction n with
    | zero =>
      have h := hp.add (tail 0)
      have e : (fun t => hom (line (p::w) t) 1) =
          (fun t : ℝ => p.1+t*p.2) + (fun t => hom (line w t) 1) := by
        funext t
        change (p.1+t*p.2)*hom (line (p::w) t) 0 + hom (line w t) 1 = _
        rw [start,mul_one]
        rfl
      rw [e]
      simpa [mark,start,dotV] using h
    | succ n ih =>
      have h := (hp.mul ih).add (tail (n+1))
      have e : dotV (p::w) (mark (base (p::w)) (n+1)) =
          p.2 * hom (base (p::w)) (n+1) +
          p.1 * dotV (p::w) (mark (base (p::w)) n) + dotV w (mark (base w) (n+1)) := by
        change p.2 * (p.1 * mark (p.1::base w) n p.1 + hom (p.1::base w) (n+1)) +
          dotV w (mark (p.1::base w) (n+1)) =
          p.2 * hom (p.1::base w) (n+1) +
          p.1 * (p.2 * mark (p.1::base w) n p.1 + dotV w (mark (p.1::base w) n)) + _
        rw [dotStep]
        ring
      rw [e]
      simp only [zeroLine,zero_mul,add_zero] at h
      exact h

/-- `x` is a critical point of `h₆` on its sphere: every tangent direction has zero derivative. -/
def Stationary (x : List ℝ) : Prop :=
  ∀ w : PathData, base w = x → dotV w id = 0 →
    HasDerivAt (fun t => hom (line w t) 6) 0 0

theorem dotZero (w : PathData) (f : ℝ → ℝ) (L : ℝ)
    (h : tally (fun z => (f z - L*z)^2) (base w) = 0) :
    dotV w f = L * dotV w id := by
  have pos (x : List ℝ) : 0 ≤ tally (fun z => (f z - L*z)^2) x := by
    induction x with
    | nil => exact le_rfl
    | cons a x ih => exact add_nonneg (sq_nonneg _) ih
  induction w with
  | nil => simp [dotV]
  | cons p w ih =>
    change (f p.1 - L*p.1)^2 + tally (fun z => (f z - L*z)^2) (base w) = 0 at h
    have hz : (f p.1 - L*p.1)^2 = 0 := by linarith [pos (base w),sq_nonneg (f p.1 - L*p.1)]
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    change p.2 * f p.1 + dotV w f = L * (p.2*p.1 + dotV w id)
    rw [eq,ih (by linarith only [h,hz])]
    ring

theorem ofRows {x : List ℝ} {a b c A C L : ℝ} (hx : blocks x a b c A C)
    (r : Rows x a b c L) : Stationary x := by
  intro w hw ht
  have h := velocity w 5
  rw [hw] at h
  have e : tally (fun z => (mark x 5 z - L*z)^2) (base w) = 0 := by
    rw [hw,hx]
    simp [mark,r.1,r.2.1,r.2.2]
  rw [dotZero w _ L e,ht,mul_zero] at h
  exact h

theorem probe (x : List ℝ) (v f : ℝ → ℝ) :
    dotV (x.map (fun z => (z,v z))) f = tally (fun z => v z * f z) x := by
  induction x with
  | nil => rfl
  | cons z x ih =>
    simp only [List.map_cons,dotV,List.sum_cons,tally] at ih ⊢
    rw [ih]

/-- At a unit critical list the root equations hold with `L = 6 h₆(x)`. -/
theorem forced {x : List ℝ} {a b c A C : ℝ} (hx : blocks x a b c A C)
    (ha : 0 < A) (hc : 0 < C) (unit : A*a^2+b^2+C*c^2 = 1) (stat : Stationary x) :
    Rows x a b c (6 * hom x 6) := by
  let L := 6 * hom x 6
  let g := mark x 5
  let v := fun z => g z - L*z
  let w := x.map (fun z => (z,v z))
  have hw : base w = x := by simp [w,base,Function.comp_def]
  have e := eulerSum x 5
  rw [hx] at e
  norm_num at e
  change A*(a*g a)+b*g b+C*(c*g c) = 6 * hom x 6 at e
  have tang : A*(v a*a)+v b*b+C*(v c*c) = 0 := by
    unfold v L
    linarith only [e,congrArg (fun z => (6 * hom x 6)*z) unit]
  have ht : dotV w id = 0 := by
    unfold w
    rw [probe,hx]
    exact tang
  have hv := velocity w 5
  rw [hw] at hv
  have hz : dotV w g = 0 := hv.unique (stat w hw ht)
  unfold w at hz
  rw [probe,hx] at hz
  have sq : A*(v a)^2 + (v b)^2 + C*(v c)^2 = 0 := by
    unfold v at hz tang ⊢
    linarith only [hz,congrArg (fun z => L*z) tang]
  have ap := mul_nonneg ha.le (sq_nonneg (v a))
  have cp := mul_nonneg hc.le (sq_nonneg (v c))
  have bp := sq_nonneg (v b)
  have ea := (mul_eq_zero.mp (show A*(v a)^2 = 0 by linarith only [sq,ap,bp,cp])).resolve_left ha.ne'
  have eb : (v b)^2 = 0 := by linarith only [sq,ap,bp,cp]
  have ec := (mul_eq_zero.mp (show C*(v c)^2 = 0 by linarith only [sq,ap,bp,cp])).resolve_left hc.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ea),sub_eq_zero.mp (sq_eq_zero_iff.mp eb),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ec)⟩

/-- Criticality on the unit sphere is equivalent to the three root equations. -/
theorem stationaryIff {x : List ℝ} {a b c A C : ℝ} (hx : blocks x a b c A C)
    (ha : 0 < A) (hc : 0 < C) (unit : A*a^2+b^2+C*c^2 = 1) :
    Stationary x ↔ Rows x a b c (6 * hom x 6) :=
  ⟨forced hx ha hc unit,ofRows hx⟩

/-! ## 9. The multiplier is positive, and the combined statement -/

/-- The three root equations with ordered nodes already force `0 < L`. -/
theorem multiplierPos {x : List ℝ} {a b c L : ℝ} (ab : a < b) (bc : b < c)
    (ra : poly x 2 L a = 0) (rb : poly x 2 L b = 0) (rc : poly x 2 L c = 0) : 0 < L := by
  obtain ⟨_,h3,h4⟩ := balances ab bc ra rb rc
  have spread (w : List ℝ) : 0 ≤ 2*hom w 2 - (hom w 1)^2 := by
    induction w with
    | nil => norm_num [hom]
    | cons z w h =>
      change 0 ≤ 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2
      rw [start]
      linarith [sq_nonneg z]
  have grow (z : ℝ) (w : List ℝ) :
      2*hom (z::w) 2 - (hom (z::w) 1)^2 = z^2 + (2*hom w 2 - (hom w 1)^2) := by
    change 2*(z*(z*hom w 0+hom w 1)+hom w 2) - (z*hom w 0+hom w 1)^2 = _
    rw [start]
    ring
  have pp : 0 < a^2+b^2+c^2 := by
    by_cases hz : a = 0
    · have : 0 < b := by linarith
      positivity
    · positivity
  have q (z : ℝ) : 0 < hom (z::c::b::a::x) 2 := by
    have h := grow z (c::b::a::x)
    rw [grow c,grow b,grow a] at h
    linarith only [h,pp,spread x,sq_nonneg z,sq_nonneg (hom (z::c::b::a::x) 1)]
  have row (z : ℝ) : term (c::b::a::x) 3 z = z^2*hom (z::c::b::a::x) 2 := by
    change z*(z*hom (z::c::b::a::x) 2 + hom (c::b::a::x) 3) = _
    rw [show hom (c::b::a::x) 3 = 0 from h3]
    ring
  have rest (w : List ℝ) : 0 ≤ tally (term (c::b::a::x) 3) w := by
    induction w with
    | nil => exact le_rfl
    | cons z w h =>
      refine add_nonneg ?_ h
      rw [row]
      exact mul_nonneg (sq_nonneg z) (q z).le
  have e := eulerSum (c::b::a::x) 3
  simp only [tally] at e
  rw [row,row,row,show hom (c::b::a::x) (3+1) = L from h4] at e
  have pa := mul_nonneg (sq_nonneg a) (q a).le
  have pb := mul_nonneg (sq_nonneg b) (q b).le
  have pc := mul_nonneg (sq_nonneg c) (q c).le
  have some : 0 < c^2*hom (c::c::b::a::x) 2 + (b^2*hom (b::c::b::a::x) 2 +
      (a^2*hom (a::c::b::a::x) 2 + tally (term (c::b::a::x) 3) x)) := by
    by_cases hz : a = 0
    · have hb : 0 < b := by linarith
      have := mul_pos (sq_pos_of_ne_zero hb.ne') (q b)
      linarith only [this,pa,pc,rest x]
    · have := mul_pos (sq_pos_of_ne_zero hz) (q a)
      linarith only [this,pb,pc,rest x]
  norm_num at e
  linarith only [some,e]

/-- A unit list with exactly three values `a < b < c`, the middle one occurring once,
that is a critical point of `h₆` on the unit sphere. -/
theorem criticalSix {x : List ℝ} {a b c A C : ℝ}
    (f : blocks x a b c A C) (wa : 1 ≤ A) (wc : 1 ≤ C) (ab : a < b) (bc : b < c)
    (unit : A*a^2+b^2+C*c^2 = 1) (stat : Stationary x) :
    let L := 6 * hom x 6
    let da := delta x 2 L a
    let db := delta x 2 L b
    let dc := delta x 2 L c
    0 < L ∧ 0 < da ∧ db < 0 ∧ 0 < dc ∧
    -1/2 ≤ L*(1/da+1/db+1/dc) ∧
    (L*(1/da+1/db+1/dc) = -1/2 ↔ b = 0 ∧ a+c = 0 ∧ A = C) ∧
    3/4 ≤ 1+L/outer A da+L/(2*db)+L/outer C dc ∧
    (1+L/outer A da+L/(2*db)+L/outer C dc = 3/4 ↔ b = 0 ∧ a+c = 0 ∧ A = 1 ∧ C = 1) ∧
    ∃ u v w : ℝ, a*u+b*v+c*w = 0 ∧ form (outer A da) (2*db) (outer C dc) L u v w < 0 := by
  intro L da db dc
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  obtain ⟨ea,eb,ec⟩ := forced f ap cp unit stat
  have ra : poly x 2 L a = 0 := sub_eq_zero.mpr ea
  have rb : poly x 2 L b = 0 := sub_eq_zero.mpr eb
  have rc : poly x 2 L c = 0 := sub_eq_zero.mpr ec
  have hl := multiplierPos ab bc ra rb rc
  obtain ⟨pa,pb,pc,det,neg⟩ := sexticDescent f wa wc ab bc hl ra rb rc
  obtain ⟨eqR,eqF⟩ := equalitySix f wa wc ab bc hl ra rb rc
  have unweight {w d : ℝ} (hw : 0 < w) (h : 0 < outer w d) : 0 < d :=
    pos_of_mul_pos_right ((div_pos_iff_of_pos_right hw).mp h) (by linarith : 0 ≤ w+1)
  exact ⟨hl,unweight ap pa,by linarith only [show 2*db < 0 from pb],unweight cp pc,
    (sharpCriticalSix f wa wc ab bc hl ra rb rc).1,eqR,det,eqF,neg unit⟩

end
end OAMD.Split
