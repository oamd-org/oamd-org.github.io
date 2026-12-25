import Main

/-! The main statements again, written with Mathlib notions only. Each is derived from `Main.lean`. -/

open Real

/-- Theorem 1: the least value of `‖z + t x‖` for `‖x‖ = 1`, `‖z‖ = r` and `‖z - x‖ = ‖z + x‖`,
over all normed planes. -/
example (r : ℝ) (hr : 0 < r) :
    IsLeast {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Module.finrank ℝ E = 2 ∧ ∃ (x z : E) (t : ℝ), ‖x‖ = 1 ∧ ‖z‖ = r ∧ ‖z - x‖ = ‖z + x‖ ∧
        c = ‖z + t • x‖}
      (if r ≤ 2 - √2 then r / (2 - r) else r - (3 - 2 * √2)) :=
  OAMD.IsoscelesSine.profile_isLeast hr

/-- Theorem 1: for every `r > 0` the plane `ℝ²` with the maximum norm attains this value. -/
example (r : ℝ) (hr : 0 < r) :
    ∃ (x z : ℝ × ℝ) (t : ℝ), ‖x‖ = 1 ∧ ‖z‖ = r ∧ ‖z - x‖ = ‖z + x‖ ∧
      ‖z + t • x‖ = if r ≤ 2 - √2 then r / (2 - r) else r - (3 - 2 * √2) :=
  OAMD.IsoscelesSine.profile_sharp hr

/-- Theorem 1, lower bound, in every real normed space. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x z : E) (hx : ‖x‖ = 1)
    (h : ‖z - x‖ = ‖z + x‖) (t : ℝ) :
    (if ‖z‖ ≤ 2 - √2 then ‖z‖ / (2 - ‖z‖) else ‖z‖ - (3 - 2 * √2)) ≤ ‖z + t • x‖ :=
  OAMD.IsoscelesSine.profile_lower hx h t

/-- The linear form of the lower bound, for vectors of any length. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x z : E)
    (h : ‖z - x‖ = ‖z + x‖) (t : ℝ) : ‖z‖ - (3 - 2 * √2) * ‖x‖ ≤ ‖z + t • x‖ :=
  OAMD.IsoscelesSine.iso_lower h t

/-- The constant `c_B`, written out: the infimum over unit vectors `x`, over the points `w = z / ‖z‖`
of `P_I(x)`, and over real `t`, of `‖w + t x‖`. -/
noncomputable def auditCB (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  ⨅ x : {x : E // ‖x‖ = 1},
    ⨅ w : {w : E // ∃ z : E, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖z - x.1‖ = ‖z + x.1‖ ∧ w = ‖z‖⁻¹ • z},
      ⨅ t : ℝ, ‖w.1 + t • x.1‖

/-- Theorem 2: `1/2` is the least value of `c_B` over all normed planes. -/
example : IsLeast {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Module.finrank ℝ E = 2 ∧ c = auditCB E} (1 / 2) :=
  OAMD.IsoscelesSine.cB_isLeast

/-- Theorem 2: equality exactly when the plane is `ℝ²` with the maximum norm, up to a linear isometry. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Module.finrank ℝ E = 2) :
    auditCB E = 1 / 2 ↔ Nonempty (E ≃ₗᵢ[ℝ] ℝ × ℝ) :=
  OAMD.IsoscelesSine.cB_eq_half_iff h

/-- The sets in the definition of `c_B` are not empty: every unit vector `x` of a plane has such a `z`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Module.finrank ℝ E = 2) (x : E)
    (hx : ‖x‖ = 1) : ∃ z : E, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖z - x‖ = ‖z + x‖ :=
  OAMD.IsoscelesSine.exists_isosceles (by omega) hx

/-- Every single value is larger than `1/2`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x z : E) (hx : ‖x‖ = 1)
    (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (h : ‖z - x‖ = ‖z + x‖) :
    1 / 2 < ⨅ t : ℝ, ‖‖z‖⁻¹ • z + t • x‖ :=
  OAMD.IsoscelesSine.half_lt_of_mem ⟨x, z, hx, hz, hz1, h, rfl⟩

/-- Corollary 3, second bound (with `φ`). -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : u + v ≠ 0) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 * (‖u + v‖ * (if ‖u - v‖ / ‖u + v‖ ≤ 2 - √2
      then ‖u - v‖ / ‖u + v‖ / (2 - ‖u - v‖ / ‖u + v‖)
      else ‖u - v‖ / ‖u + v‖ - (3 - 2 * √2))) ≤ ‖a • u - b • v‖ :=
  OAMD.IsoscelesSine.dunkl_williams_phi hu hv huv ha hb

/-- Corollary 3, first bound (linear form). -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 * (‖u - v‖ - (3 - 2 * √2) * ‖u + v‖) ≤ ‖a • u - b • v‖ :=
  OAMD.IsoscelesSine.dunkl_williams_linear hu hv ha hb

#print axioms OAMD.IsoscelesSine.profile_isLeast
#print axioms OAMD.IsoscelesSine.cB_isLeast
#print axioms OAMD.IsoscelesSine.cB_eq_half_iff
#print axioms OAMD.IsoscelesSine.dunkl_williams_phi
#print axioms OAMD.IsoscelesSine.dunkl_williams_linear
