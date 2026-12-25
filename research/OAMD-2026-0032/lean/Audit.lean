import Main

/-!
Audit: the main statements restated from scratch, using Mathlib primitives only.
The paper (arXiv:2303.06474v2): `S` is free for the arrangement `(a₁,…,aₙ)` if
`lcm(aᵢ, gcd(aᵢ₊₁,…,aₙ)) ∈ ⟨aᵢ₊₁,…,aₙ⟩` for all `i`; universally free if free for every arrangement.
An exponent vector is a function `u : ℕ → ℕ` (`u a` is the exponent of `x_a`); its degree over `A`
is `∑_{a ∈ A} u(a)·a`. A binomial `x^u - x^v` of the toric ideal `I_A` is a pair `(u, v)` of
vectors supported on `A` with equal degree.
-/

/-- Main theorem (`Gr_A = M_A`, one part of Conjecture 5.4 of the source): for a universally free set
`A` of positive integers, a binomial `x^u - x^v` is primitive (in the Graver basis) if and only if
`u` and `v` lie in different connected components of the fibre graph of their degree (the
fibre-graph description of the universal Markov basis). -/
example (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a)
    (hA : ∀ l : List ℕ, l.Nodup → l.toFinset = A → ∀ i (hi : i + 1 < l.length),
        Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
          AddSubmonoid.closure {x | x ∈ l.drop (i + 1)})
    (u v : ℕ → ℕ) :
    ((∀ k, u k ≠ 0 → k ∈ A) ∧ (∀ k, v k ≠ 0 → k ∈ A) ∧ u ≠ v ∧
        ∑ a ∈ A, u a * a = ∑ a ∈ A, v a * a ∧
        ∀ u' v' : ℕ → ℕ, u' ≤ u → v' ≤ v → u' ≠ v' →
          ∑ a ∈ A, u' a * a = ∑ a ∈ A, v' a * a → u' = u ∧ v' = v) ↔
      ((∀ k, u k ≠ 0 → k ∈ A) ∧ (∀ k, v k ≠ 0 → k ∈ A) ∧ u ≠ v ∧
        ∑ a ∈ A, u a * a = ∑ a ∈ A, v a * a ∧
        ¬ Relation.ReflTransGen
            (fun w w' : ℕ → ℕ => (∀ k, w k ≠ 0 → k ∈ A) ∧ (∀ k, w' k ≠ 0 → k ∈ A) ∧
              ∑ a ∈ A, w a * a = ∑ a ∈ A, u a * a ∧ ∑ a ∈ A, w' a * a = ∑ a ∈ A, u a * a ∧
              ∃ a, w a ≠ 0 ∧ w' a ≠ 0) u v) :=
  UnivFree.graver_iff_markov A h0 hA u v

/-- Sanity check: `x_2^3 - x_3^2` is primitive for `A = {2, 3}`, so the Graver condition above is
not vacuous. -/
example : ∀ u' v' : ℕ → ℕ, u' ≤ (fun k => if k = 2 then 3 else 0) →
    v' ≤ (fun k => if k = 3 then 2 else 0) → u' ≠ v' →
    ∑ a ∈ ({2, 3} : Finset ℕ), u' a * a = ∑ a ∈ ({2, 3} : Finset ℕ), v' a * a →
      u' = (fun k => if k = 2 then 3 else 0) ∧ v' = (fun k => if k = 3 then 2 else 0) :=
  UnivFree.graver_two_three.2.2.2.2

/-- Conjecture 5.5 of arXiv:2303.06474v2 in normalised form, for any finite set of positive
integers with at least two elements. -/
example (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) (h2 : 2 ≤ A.card) :
    (∀ l : List ℕ, l.Nodup → l.toFinset = A → ∀ i (hi : i + 1 < l.length),
        Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
          AddSubmonoid.closure {x | x ∈ l.drop (i + 1)}) ↔
    ∃ B C : Finset ℕ, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A ∧
      Nat.lcm (B.gcd id) (C.gcd id) = A.lcm id ∧
      (∀ l : List ℕ, l.Nodup → l.toFinset = B → ∀ i (hi : i + 1 < l.length),
        Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
          AddSubmonoid.closure {x | x ∈ l.drop (i + 1)}) ∧
      (∀ l : List ℕ, l.Nodup → l.toFinset = C → ∀ i (hi : i + 1 < l.length),
        Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
          AddSubmonoid.closure {x | x ∈ l.drop (i + 1)}) :=
  UnivFree.conjecture_glue A h0 h2

/-- Triple criterion: universally free iff, for any three distinct elements, two of the three
pairwise lcms are divisible by the third element (i.e. equal the lcm of the three). -/
example (A : Finset ℕ) (h0 : ∀ a ∈ A, 0 < a) :
    (∀ l : List ℕ, l.Nodup → l.toFinset = A → ∀ i (hi : i + 1 < l.length),
        Nat.lcm (l[i]'(by omega)) ((l.drop (i + 1)).foldr Nat.gcd 0) ∈
          AddSubmonoid.closure {x | x ∈ l.drop (i + 1)}) ↔
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x ∣ Nat.lcm y z ∧ y ∣ Nat.lcm x z) ∨ (x ∣ Nat.lcm y z ∧ z ∣ Nat.lcm x y) ∨
        (y ∣ Nat.lcm x z ∧ z ∣ Nat.lcm x y) :=
  UnivFree.universallyFree_iff_triples A h0
