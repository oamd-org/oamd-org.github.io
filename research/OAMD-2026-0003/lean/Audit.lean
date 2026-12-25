import Main
open Finset OAMD.Profile

example {r h d : ℕ} (hr : 4 ≤ r) (hh : r < h) (hd : 3 ≤ d)
    (lower : 2^(d-1) ≤ r) (upper : r < 2^d) :
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = h ∧ (∀ e ∈ H, e.card = r) ∧
      (∀ A : Finset α, A.Nonempty → (Aᶜ).Nonempty → ∃ e ∈ H, Cross A e) ∧
      (¬ ∃ x : α, ∃ e ∈ H, x ∈ e ∧ ∀ g ∈ H, x ∈ g → g = e) ∧
      ∃ m : ℕ, ∃ G : Finset (Finset (Fin m)), ∃ P : Finset (Fin m),
        (∀ g ∈ G, g.card = r) ∧
        (¬ Copy H G ∧ ∀ M : Finset (Fin m), M.card = r → M ∉ G → Copy H (insert M G)) ∧
        ((∃ g ∈ G, g ⊆ P) ∧ ∀ g ∈ G, ¬ Cross P g) ∧ 0 < (Pᶜ).card) ↔
      d*(r+1) ≤ h ∨ (d*(r+1)=h+1 ∧ (r=2^(d-1) ∨ r=2^(d-1)+1)) := by
  have a := (extremal_order hr hh hd lower upper).1
  unfold threshold at a
  constructor
  · rintro ⟨α,b,c,H,t,u,l,v,m,G,P,g⟩
    have ok := a.mp ⟨α,b,c,H,t,u,l,v,m,m,le_rfl,G,P,g⟩
    split at ok <;> omega
  · intro ok
    obtain ⟨α,b,c,H,t,u,l,v,_,m,_,G,P,g⟩ := a.mpr (by split <;> omega)
    exact ⟨α,b,c,H,t,u,l,v,m,G,P,g⟩

example {r h : ℕ} (hr : 4 ≤ r) (hh : r < h) :
    ∀ (α : Type) [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
      Fintype.card α = h → Uniform r H → Connected H → ¬ Leaf H →
      (∃ n, Host r H n) → ∃ m, m + 2*(r+1) ≤ 2*h ∧
        ∃ G : Finset (Finset (Fin m)), ∃ P : Finset (Fin m),
          Uniform r G ∧ Sat r H G ∧ Closed G P ∧ 0 < (Pᶜ).card := by
  intro α a b H card u c l ex
  obtain ⟨d,_,_,_,all⟩ := all_uniformities hr
  obtain ⟨m,le,g⟩ := (all h hh).2.2 α H card u c l ex
  exact ⟨m,by omega,g⟩

example : ¬ Admissible 16 83 ∧ Admissible 16 84 ∧
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = 84 ∧ Uniform 16 H ∧ Connected H ∧ ¬ Leaf H ∧
        Host 16 H 134 ∧ ¬ Host 16 H 133 := by
  have bound (t : ℕ) (ht : 16 < t) :=
    extremal_order (d:=5) (r:=16) (by decide) ht (by decide) (by decide) (by decide)
  refine ⟨fun bad => (by decide : ¬ threshold 16 5 ≤ 83)
    ((bound _ (by decide : 16 < 83)).1.mp bad),(bound 84 (by decide)).1.mpr (by decide),?_⟩
  obtain ⟨α,a,b,H,card,u,c,l,w⟩ := (bound 84 (by decide)).2.1 (by decide)
  exact ⟨α,a,b,H,card,u,c,l,(w _).mpr (by decide),
    fun bad => (by decide : ¬ 2*84-2*(16+1) ≤ 133) ((w _).mp bad)⟩

example : ¬ Admissible 17 88 ∧ Admissible 17 89 ∧
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = 89 ∧ Uniform 17 H ∧ Connected H ∧ ¬ Leaf H ∧
        Host 17 H 142 ∧ ¬ Host 17 H 141 := by
  have bound (t : ℕ) (ht : 17 < t) :=
    extremal_order (d:=5) (r:=17) (by decide) ht (by decide) (by decide) (by decide)
  refine ⟨fun bad => (by decide : ¬ threshold 17 5 ≤ 88)
    ((bound _ (by decide : 17 < 88)).1.mp bad),(bound 89 (by decide)).1.mpr (by decide),?_⟩
  obtain ⟨α,a,b,H,card,u,c,l,w⟩ := (bound 89 (by decide)).2.1 (by decide)
  exact ⟨α,a,b,H,card,u,c,l,(w _).mpr (by decide),
    fun bad => (by decide : ¬ 2*89-2*(17+1) ≤ 141) ((w _).mp bad)⟩

example : ¬ Admissible 18 94 ∧ Admissible 18 95 ∧
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : Finset (Finset α)),
      Fintype.card α = 95 ∧ Uniform 18 H ∧ Connected H ∧ ¬ Leaf H ∧
        Host 18 H 152 ∧ ¬ Host 18 H 151 := by
  have bound (t : ℕ) (ht : 18 < t) :=
    extremal_order (d:=5) (r:=18) (by decide) ht (by decide) (by decide) (by decide)
  refine ⟨fun bad => (by decide : ¬ threshold 18 5 ≤ 94)
    ((bound _ (by decide : 18 < 94)).1.mp bad),(bound 95 (by decide)).1.mpr (by decide),?_⟩
  obtain ⟨α,a,b,H,card,u,c,l,w⟩ := (bound 95 (by decide)).2.1 (by decide)
  exact ⟨α,a,b,H,card,u,c,l,(w _).mpr (by decide),
    fun bad => (by decide : ¬ 2*95-2*(18+1) ≤ 151) ((w _).mp bad)⟩
