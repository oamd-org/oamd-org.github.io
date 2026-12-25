import Main
open Finset

/-- The numerical condition, restated without the definitions of the proof file. -/
theorem saves_iff {r D s d : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (rs : r < s) : OAMD.Profile.Saves r D s d ↔ D = (s-2).choose (r-1) + 1 ∧
      ((r = 16 ∧ s ≤ 22) ∨ (r = 5 ∧ s ≤ 8) ∨ (r = 2^(d-1) ∧ 4*(s-1) ≤ 5*r) ∨
        (r = 2^(d-1)+1 ∧ 2*(s-1) ≤ 3*(r-1))) := by
  have hd : 3 ≤ d := by
    by_contra no
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ 2 by omega)
    omega
  obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3,by omega⟩
  have e1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
  have e2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ,e1]; omega
  have e3 : 2^(k+3) = 8*2^k := by rw [Nat.pow_succ,e2]; omega
  have shape : 2^k = 1 ∨ 2^k = 2 ∨ ∃ m, 2^k = 4*m := by
    match k with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | n+2 => exact .inr (.inr ⟨2^n,by rw [Nat.pow_succ,Nat.pow_succ]; omega⟩)
  unfold OAMD.Profile.Saves OAMD.Profile.reach
  rw [show k+3-1 = k+2 by omega,e2] at lo ⊢
  rw [show k+3-2 = k+1 by omega,e1]
  rw [e3] at hi
  refine and_congr_right (fun _ => ?_)
  rcases shape with h|h|⟨m,h⟩ <;> rw [h] at lo hi ⊢ <;> split_ifs <;> omega

/-- `H` has a disconnected saturated host with an edge on exactly `m` vertices.
Every notion is written out: `G` has edges of size `r` only and contains no copy of `H`, every
missing edge creates a copy, and `P` contains an edge, is crossed by no edge, and is not
everything. -/
def IsHost {α : Type*} [DecidableEq α] (r : ℕ) (H : Finset (Finset α)) (m : ℕ) : Prop :=
  ∃ G : Finset (Finset (Fin m)), ∃ P : Finset (Fin m),
    (∀ g ∈ G, g.card = r) ∧
    (¬ ∃ f : α ↪ Fin m, ∀ e ∈ H, e.map f ∈ G) ∧
    (∀ M : Finset (Fin m), M.card = r → M ∉ G →
      ∃ f : α ↪ Fin m, ∀ e ∈ H, e.map f ∈ insert M G) ∧
    (∃ g ∈ G, g ⊆ P) ∧ (∀ g ∈ G, ¬ ((∃ x ∈ g, x ∈ P) ∧ ∃ y ∈ g, y ∉ P)) ∧
    ∃ y, y ∉ P

/-- `H` is a connected hypergraph with edges of size `r` and all degrees at least `D`. -/
def IsPattern {α : Type*} [DecidableEq α] [Fintype α] (r D : ℕ) (H : Finset (Finset α)) : Prop :=
  (∀ e ∈ H, e.card = r) ∧
  (∀ A : Finset α, (∃ x, x ∈ A) → (∃ y, y ∉ A) →
    ∃ e ∈ H, (∃ x ∈ e, x ∈ A) ∧ ∃ y ∈ e, y ∉ A) ∧
  ∀ v : α, D ≤ (H.filter (fun e => v ∈ e)).card

theorem host_iff {α : Type*} [Fintype α] [DecidableEq α] {r n : ℕ} {H : Finset (Finset α)} :
    OAMD.Profile.Host r H n ↔ ∃ m ≤ n, IsHost r H m := by
  constructor
  · rintro ⟨m,le,G,P,u,⟨free,sat⟩,⟨edge,cut⟩,pos⟩
    obtain ⟨y,hy⟩ := card_pos.mp pos
    exact ⟨m,le,G,P,u,free,sat,edge,cut,y,mem_compl.mp hy⟩
  · rintro ⟨m,le,G,P,u,free,sat,edge,cut,y,hy⟩
    exact ⟨m,le,G,P,u,⟨free,sat⟩,⟨edge,cut⟩,card_pos.mpr ⟨y,mem_compl.mpr hy⟩⟩

theorem pattern_iff {α : Type*} [Fintype α] [DecidableEq α] {r D : ℕ} {H : Finset (Finset α)} :
    IsPattern r D H ↔ OAMD.Profile.Uniform r H ∧ OAMD.Profile.Connected H ∧
      OAMD.Profile.MinDeg D H := by
  constructor
  · rintro ⟨u,c,d⟩
    exact ⟨u,fun A ⟨x,hx⟩ ⟨y,hy⟩ => c A ⟨x,hx⟩ ⟨y,mem_compl.mp hy⟩,d⟩
  · rintro ⟨u,c,d⟩
    exact ⟨u,fun A ⟨x,hx⟩ ⟨y,hy⟩ => c A ⟨x,hx⟩ ⟨y,mem_compl.mpr hy⟩,d⟩

theorem possible_iff {r D h : ℕ} : OAMD.Profile.Possible r D h ↔
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ IsPattern r D H ∧ ∃ m, IsHost r H m := by
  constructor
  · rintro ⟨α,i,j,H,card,u,c,md,n,hn⟩
    obtain ⟨m,_,hm⟩ := host_iff.mp hn
    exact ⟨α,i,j,H,card,pattern_iff.mpr ⟨u,c,md⟩,m,hm⟩
  · rintro ⟨α,i,j,H,card,p,m,hm⟩
    obtain ⟨u,c,md⟩ := pattern_iff.mp p
    exact ⟨α,i,j,H,card,u,c,md,m,host_iff.mpr ⟨m,le_rfl,hm⟩⟩

/-- Part (a): which orders occur. -/
theorem part_a {r D s d h : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (hD : 2 ≤ D) (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1)) (hh : r < h) :
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ IsPattern r D H ∧ ∃ m, IsHost r H m) ↔
    d*s ≤ h ∨ (h+1 = d*s ∧ D = (s-2).choose (r-1) + 1 ∧
      ((r = 16 ∧ s ≤ 22) ∨ (r = 5 ∧ s ≤ 8) ∨ (r = 2^(d-1) ∧ 4*(s-1) ≤ 5*r) ∨
        (r = 2^(d-1)+1 ∧ 2*(s-1) ≤ 3*(r-1)))) := by
  have rs : r < s := by
    by_contra no
    have := Nat.choose_le_choose (r-1) (show s-1 ≤ r-1 by omega)
    rw [Nat.choose_self] at this
    omega
  rw [← saves_iff hr lo hi rs,← possible_iff]
  exact (OAMD.Profile.degree_threshold hr lo hi hD sig su hh).1

/-- Part (a): at every order that occurs, the largest finite least host order is `2h-2s`. -/
theorem part_a_largest {r D s d h : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (hD : 2 ≤ D) (sig : (s-2).choose (r-1) < D) (su : D ≤ (s-1).choose (r-1)) (hh : r < h)
    (ok : ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ IsPattern r D H ∧ ∃ m, IsHost r H m) :
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ IsPattern r D H ∧ IsHost r H (2*h-2*s) ∧
      ∀ m, IsHost r H m → 2*h-2*s ≤ m) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
      Fintype.card α = h → IsPattern r D H → (∃ m, IsHost r H m) →
      ∃ m ≤ 2*h-2*s, IsHost r H m := by
  obtain ⟨_,b,c⟩ := OAMD.Profile.degree_threshold hr lo hi hD sig su hh
  obtain ⟨α,i,j,H,card,u,cn,md,w⟩ := b (possible_iff.mpr ok)
  have least : ∀ m, IsHost r H m → 2*h-2*s ≤ m := fun m hm =>
    (w m).mp (host_iff.mpr ⟨m,le_rfl,hm⟩)
  obtain ⟨m,le,hm⟩ := host_iff.mp ((w _).mpr le_rfl)
  have eq : m = 2*h-2*s := le_antisymm le (least m hm)
  refine ⟨⟨α,i,j,H,card,pattern_iff.mpr ⟨u,cn,md⟩,eq ▸ hm,least⟩,?_⟩
  intro α _ _ H card p ⟨m,hm⟩
  obtain ⟨u,cn,md⟩ := pattern_iff.mp p
  exact host_iff.mp (c α H card u cn md ⟨m,host_iff.mpr ⟨m,le_rfl,hm⟩⟩)

/-- Part (b): edges of size three. -/
theorem part_b {D s h : ℕ} (hD : 2 ≤ D) (sig : (s-2).choose 2 < D) (su : D ≤ (s-1).choose 2)
    (hh : 3 < h) :
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ IsPattern 3 D H ∧ ∃ m, IsHost 3 H m) ↔ 2*s ≤ h :=
  possible_iff.symm.trans (OAMD.Profile.uniformity_three hD sig su hh).1

/-- Part (d): with a vertex of degree one the least host order is the order of the pattern. -/
theorem part_d {α : Type} [Fintype α] [DecidableEq α] {H : Finset (Finset α)} {r : ℕ}
    (p : IsPattern r 1 H) (hr : 2 ≤ r) (hh : r < Fintype.card α)
    (one : ∃ v, (H.filter (fun e => v ∈ e)).card = 1) :
    IsHost r H (Fintype.card α) ∧ ∀ m, IsHost r H m → Fintype.card α ≤ m := by
  obtain ⟨u,c,_⟩ := pattern_iff.mp p
  obtain ⟨v,hv⟩ := one
  obtain ⟨e,he⟩ := card_eq_one.mp hv
  have leaf : OAMD.Profile.Leaf H := by
    have inc : e ∈ H.filter (fun e => v ∈ e) := he ▸ mem_singleton_self e
    refine ⟨v,e,(mem_filter.mp inc).1,(mem_filter.mp inc).2,fun g hg vg => ?_⟩
    exact mem_singleton.mp (he ▸ mem_filter.mpr ⟨hg,vg⟩)
  have w (n : ℕ) := OAMD.Profile.leaf_exact (n:=n) u c hr hh leaf
  have least : ∀ m, IsHost r H m → Fintype.card α ≤ m := fun m hm =>
    (w m).mp (host_iff.mpr ⟨m,le_rfl,hm⟩)
  obtain ⟨m,le,hm⟩ := host_iff.mp ((w _).mpr le_rfl)
  exact ⟨le_antisymm le (least m hm) ▸ hm,least⟩

/-- Degrees three to `r` never save a vertex. -/
example {r D d h : ℕ} (hr : 4 ≤ r) (lo : 2^(d-1) ≤ r) (hi : r < 2^d)
    (hD : 3 ≤ D) (Dr : D ≤ r) (hh : r < h) :
    OAMD.Profile.Possible r D h ↔ d*(r+1) ≤ h :=
  (OAMD.Profile.middle_degrees hr lo hi hD Dr hh).1

-- Edge size 4, degree 5: order 17 is possible and 16 is not.
example : OAMD.Profile.Possible 4 5 17 ∧ ¬ OAMD.Profile.Possible 4 5 16 := by
  have t (h : ℕ) (hh : 4 < h) := (OAMD.Profile.degree_threshold (r:=4) (D:=5) (s:=6) (d:=3)
    (h:=h) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hh).1
  exact ⟨(t 17 (by decide)).mpr (.inr ⟨by decide,by decide,by decide⟩),
    fun bad => by rcases (t 16 (by decide)).mp bad with h|h <;> omega⟩

-- Edge size 4, degree 11: the pattern stops and 21 is least.
example : OAMD.Profile.Possible 4 11 21 ∧ ¬ OAMD.Profile.Possible 4 11 20 := by
  have t (h : ℕ) (hh : 4 < h) := (OAMD.Profile.degree_threshold (r:=4) (D:=11) (s:=7) (d:=3)
    (h:=h) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hh).1
  exact ⟨(t 21 (by decide)).mpr (.inl (by decide)),fun bad => by
    rcases (t 20 (by decide)).mp bad with h|h
    · omega
    · exact absurd h.2.2 (by decide)⟩

-- The sporadic case: edge size 16, blocks of 22.
example : OAMD.Profile.Possible 16 15505 109 ∧ ¬ OAMD.Profile.Possible 16 15505 108 := by
  have t (h : ℕ) (hh : 16 < h) := (OAMD.Profile.degree_threshold (r:=16) (D:=15505) (s:=22) (d:=5)
    (h:=h) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hh).1
  exact ⟨(t 109 (by decide)).mpr (.inr ⟨by decide,by decide +kernel,by decide⟩),
    fun bad => by rcases (t 108 (by decide)).mp bad with h|h <;> omega⟩

-- The same with blocks of 23: edge size 16 no longer saves a vertex.
example : OAMD.Profile.Possible 16 54265 115 ∧ ¬ OAMD.Profile.Possible 16 54265 114 := by
  have t (h : ℕ) (hh : 16 < h) := (OAMD.Profile.degree_threshold (r:=16) (D:=54265) (s:=23) (d:=5)
    (h:=h) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hh).1
  exact ⟨(t 115 (by decide)).mpr (.inl (by decide)),fun bad => by
    rcases (t 114 (by decide)).mp bad with h|h
    · omega
    · exact absurd h.2.2 (by decide)⟩

-- For all `r ≥ 2` and `D ≥ 1` a number `s` as in the hypotheses exists.
example {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) :
    ∃ s, (s-2).choose (r-1) < D ∧ D ≤ (s-1).choose (r-1) := by
  have ex : ∃ s, D ≤ (s-1).choose (r-1) := by
    refine ⟨D+r,?_⟩
    have h : ∀ n, n + 1 ≤ (n+(r-1)).choose (r-1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨q,hq⟩ : ∃ q, r-1 = q+1 := ⟨r-2,by omega⟩
        rw [hq] at ih ⊢
        rw [show n+1+(q+1) = (n+(q+1))+1 by omega,Nat.choose_succ_succ']
        have := Nat.choose_pos (show q ≤ n+(q+1) by omega)
        omega
    exact (Nat.le_succ D).trans (by
      rw [show D+r-1 = D+(r-1) by omega]; exact h D)
  classical
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  by_contra no
  have small : ¬ Nat.find ex ≤ 1 := by
    intro le
    have := Nat.find_spec ex
    rw [show Nat.find ex - 1 = 0 by omega,
      Nat.choose_eq_zero_of_lt (show 0 < r-1 by omega)] at this
    omega
  have := Nat.find_min' ex (m:=Nat.find ex - 1)
    (by rw [show Nat.find ex - 1 - 1 = Nat.find ex - 2 by omega]; omega)
  omega

#print axioms OAMD.Profile.degree_threshold
#print axioms OAMD.Profile.uniformity_three
#print axioms OAMD.Profile.leaf_exact
