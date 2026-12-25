import Main

/-!
The main statements, restated without any definition from `Main.lean`.

The class is spelled out through `HasFDerivAt`, `ConvexOn` and norms, as in Definition 1.1 of
de Klerk, Glineur and Taylor. An exact step may use a ray or a whole line search. The two axes of the
rectangle are written out in terms of the first two iterates.
-/

open scoped RealInnerProductSpace
open Set

namespace Audit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ L : ℝ}

/-- `f` has gradient field `g`, is `μ`-strongly convex, and `g` is `L`-Lipschitz. -/
structure Smooth (f : E → ℝ) (g : E → E) (μ L : ℝ) : Prop where
  deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x
  convex : ConvexOn ℝ univ (fun x => f x - μ/2*‖x‖^2)
  lipschitz : ∀ x y, ‖g x - g y‖ ≤ L*‖x-y‖

example (v x : E) : innerSL ℝ v x = ⟪v,x⟫ := innerSL_apply_apply ℝ v x

/-- An exact step from `x₀` to `x₁`, not from a stationary point, with equality in the bound. -/
def Sharp (f : E → ℝ) (g : E → E) (μ L : ℝ) (xs x₀ x₁ : E) : Prop :=
  Smooth f g μ L ∧ (∀ z, f xs ≤ f z) ∧ g x₀ ≠ 0 ∧ (∃ a : ℝ, x₁ = x₀ - a • g x₀) ∧
  (∀ t : ℝ, 0 ≤ t → f x₁ ≤ f (x₀ - t • g x₀)) ∧
  f x₁ - f xs = ((L-μ)/(L+μ))^2*(f x₀ - f xs)

theorem smooth_iff {f : E → ℝ} {g : E → E} : Smooth f g μ L ↔ OAMD.LineSearch.InClass f g μ L :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem sharp_iff {f : E → ℝ} {g : E → E} {xs x₀ x₁ : E} :
    Sharp f g μ L xs x₀ x₁ ↔ OAMD.LineSearch.SharpStep f g μ L xs x₀ x₁ :=
  ⟨fun h => ⟨smooth_iff.mp h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩,
   fun h => ⟨smooth_iff.mpr h.1, h.2, h.3, h.4.1, h.4.2, h.5⟩⟩

/-- The known bound. -/
theorem known_bound (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (hf : Smooth f g μ L)
    (xs x₀ x₁ : E) (best : ∀ z, f xs ≤ f z) (a : ℝ) (step : x₁ = x₀ - a • g x₀)
    (search : ∀ t : ℝ, 0 ≤ t → f x₁ ≤ f (x₀ - t • g x₀)) :
    f x₁ - f xs ≤ ((L-μ)/(L+μ))^2*(f x₀ - f xs) :=
  OAMD.LineSearch.bound hμ hL (smooth_iff.mp hf) best ⟨⟨a, step⟩, search⟩

/-- **Theorem A.** Equality in one step holds iff `f` is the extreme quadratic on a rectangle. -/
theorem A (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (hf : Smooth f g μ L)
    (xs x₀ x₁ : E) (best : ∀ z, f xs ≤ f z) (hx : g x₀ ≠ 0) (a : ℝ) (step : x₁ = x₀ - a • g x₀)
    (search : ∀ t : ℝ, 0 ≤ t → f x₁ ≤ f (x₀ - t • g x₀)) :
    f x₁ - f xs = ((L-μ)/(L+μ))^2*(f x₀ - f xs) ↔
    ∃ p r : E, x₀ = xs + p + r ∧ ⟪p,r⟫ = 0 ∧ μ*‖p‖ = L*‖r‖ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
        f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 :=
  OAMD.LineSearch.characterisation hμ hL (smooth_iff.mp hf) best hx ⟨⟨a, step⟩, search⟩

/-- In Theorem A the axes `p`, `r` and the next iterate are unique. -/
theorem A_unique (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (hf : Smooth f g μ L)
    (xs x₀ x₁ : E) (best : ∀ z, f xs ≤ f z) (hx : g x₀ ≠ 0) (a : ℝ) (step : x₁ = x₀ - a • g x₀)
    (search : ∀ t : ℝ, 0 ≤ t → f x₁ ≤ f (x₀ - t • g x₀)) (p r : E)
    (corner : x₀ = xs + p + r) (orth : ⟪p,r⟫ = 0) (len : μ*‖p‖ = L*‖r‖)
    (val : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2) :
    x₁ = xs + ((L-μ)/(L+μ)) • (p - r) ∧
    p = (1/2 : ℝ) • ((x₀-xs) + ((L-μ)/(L+μ))⁻¹ • (x₁-xs)) ∧
    r = (1/2 : ℝ) • ((x₀-xs) - ((L-μ)/(L+μ))⁻¹ • (x₁-xs)) :=
  OAMD.LineSearch.axesUnique hμ hL (smooth_iff.mp hf) best hx ⟨⟨a, step⟩, search⟩ corner orth len val

/-- For a sharp step these axes work, and the gradient is known on the rectangle. -/
theorem A_explicit (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (xs x₀ x₁ : E)
    (h : Sharp f g μ L xs x₀ x₁) (p r : E)
    (hp : p = (1/2 : ℝ) • ((x₀-xs) + ((L-μ)/(L+μ))⁻¹ • (x₁-xs)))
    (hr : r = (1/2 : ℝ) • ((x₀-xs) - ((L-μ)/(L+μ))⁻¹ • (x₁-xs))) :
    p ≠ 0 ∧ ⟪p,r⟫ = 0 ∧ μ*‖p‖ = L*‖r‖ ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → -((L-μ)/(L+μ)) ≤ t → t ≤ 1 →
      f (xs + s • p + t • r) = f xs + (μ*s^2*‖p‖^2 + L*t^2*‖r‖^2)/2 ∧
      g (xs + s • p + t • r) = (μ*s) • p + (L*t) • r := by
  subst hp hr
  exact (OAMD.LineSearch.forced hμ hL (sharp_iff.mp h)).2.2

/-- **Theorem B.** The points where the data of a sharp step determine `f` are exactly the rectangle. -/
theorem B (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (xs x₀ x₁ : E)
    (h : Sharp f g μ L xs x₀ x₁) (z : E) :
    (∀ (f' : E → ℝ) (g' : E → E), Sharp f' g' μ L xs x₀ x₁ → f' xs = f xs → f' z = f z) ↔
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ -((L-μ)/(L+μ)) ≤ t ∧ t ≤ 1 ∧
      z = xs + s • ((1/2 : ℝ) • ((x₀-xs) + ((L-μ)/(L+μ))⁻¹ • (x₁-xs)))
             + t • ((1/2 : ℝ) • ((x₀-xs) - ((L-μ)/(L+μ))⁻¹ • (x₁-xs))) := by
  have := OAMD.LineSearch.forcedSet hμ hL (sharp_iff.mp h) z
  simp only [← sharp_iff] at this
  exact this

/-- **Theorem C.** One sharp step makes every later exact step sharp. -/
theorem C (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (xs : E) (X : ℕ → E)
    (h : Sharp f g μ L xs (X 0) (X 1))
    (steps : ∀ k, (∃ a : ℝ, X (k+1) = X k - a • g (X k)) ∧
      ∀ t : ℝ, 0 ≤ t → f (X (k+1)) ≤ f (X k - t • g (X k))) (k : ℕ) :
    X (k+1) = X k - (2/(L+μ)) • g (X k) ∧ X (k+2) - xs = ((L-μ)/(L+μ))^2 • (X k - xs) ∧
      f (X k) - f xs = ((L-μ)/(L+μ))^(2*k)*(f (X 0) - f xs) :=
  OAMD.LineSearch.forever hμ hL X (sharp_iff.mp h) steps k

/-- The `N`-step bound is attained iff the first step attains the one-step bound. -/
theorem C_many (hμ : 0 < μ) (hL : μ < L) (f : E → ℝ) (g : E → E) (hf : Smooth f g μ L)
    (xs : E) (best : ∀ z, f xs ≤ f z) (X : ℕ → E) (hx : g (X 0) ≠ 0)
    (steps : ∀ k, (∃ a : ℝ, X (k+1) = X k - a • g (X k)) ∧
      ∀ t : ℝ, 0 ≤ t → f (X (k+1)) ≤ f (X k - t • g (X k))) (N : ℕ) (hN : 1 ≤ N) :
    f (X N) - f xs = ((L-μ)/(L+μ))^(2*N)*(f (X 0) - f xs) ↔
    f (X 1) - f xs = ((L-μ)/(L+μ))^2*(f (X 0) - f xs) :=
  OAMD.LineSearch.manySteps hμ hL (smooth_iff.mp hf) X best hx steps N hN

/-- The hypotheses are not vacuous: any two orthogonal axes with `μ‖p‖ = L‖r‖` carry a sharp step. -/
theorem nonvacuous (hμ : 0 < μ) (hL : μ < L) (xs p r : E) (hp : p ≠ 0) (hpr : ⟪p,r⟫ = 0)
    (hlen : μ*‖p‖ = L*‖r‖) : ∃ (f : E → ℝ) (g : E → E),
      Sharp f g μ L xs (xs + p + r) (xs + ((L-μ)/(L+μ)) • (p - r)) := by
  obtain ⟨f, g, h⟩ := OAMD.LineSearch.attained (xs := xs) hμ hL hp hpr hlen
  exact ⟨f, g, sharp_iff.mpr h⟩

theorem not_on_a_line (hμ : 0 < μ) (hL : μ < L) (f g : ℝ → ℝ) (xs x₀ x₁ : ℝ) :
    ¬ Sharp f g μ L xs x₀ x₁ := fun h =>
  OAMD.LineSearch.notOnLine hμ hL f g xs x₀ x₁ (sharp_iff.mp h)

#print axioms known_bound
#print axioms A
#print axioms A_unique
#print axioms A_explicit
#print axioms B
#print axioms C
#print axioms C_many
#print axioms nonvacuous
#print axioms not_on_a_line

end Audit
