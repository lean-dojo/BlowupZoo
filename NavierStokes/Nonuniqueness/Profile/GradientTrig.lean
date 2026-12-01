/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedVelocity
import NavierStokes.Nonuniqueness.Profile.Smoothness

/-!
# The velocity gradient of a candidate as trigonometric tables

The frame matrix `⟪e_i, (DU) e_j⟫` of the derivative of the candidate velocity at the point of
compactified radius `β` and polar angle `θ` is the table `CompactifiedTrig.gradient` of the
velocity tables, of degree `(2M + 4, 2L + 4)`: the reciprocal radius `cos β / (s sin β)` and the
factors `cot θ` are absorbed by the quotient tables. `frame_fderiv_cartesianVelocity` identifies
its value with the frame component of the derivative at every nonzero point, the symmetry axis
included: there the frame is the limit of the frame along the meridian of the point
(`frame_fderiv_eq_of_meridian`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- The frame matrix of the velocity derivative as tables in `(β, θ)`: entry `(i, j)` is
`⟪e_i, (DU) e_j⟫`, in the frame order radial, polar, azimuthal. The coefficients are real
because those of `B` are; `CompactifiedTrig.map_gradient` and `PublishedTrig` give the rational
tables of rational arrays. -/
def gradientTrig : Fin 3 → Fin 3 → TrigPoly2 (2 * M + 4) (2 * L + 4) ℝ :=
  CompactifiedTrig.gradient B.scale B.velocityTrig

/-- At the point of compactified radius `β ∈ (0, π/2)` and polar angle `θ ∈ (0, π)` the frame
components of the velocity derivative are the values of the gradient tables. -/
theorem inner_frame_fderiv_cartesianVelocity_point (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
      (frame θ φ j)⟫ = (B.gradientTrig i j).eval β θ := by
  rw [(B.cartesianVelocity_eventuallyEq
    (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ)).fderiv_eq]
  exact CompactifiedTrig.inner_frame_fderiv_field hs hβ hθ φ B.velocityTrig_supported (by omega)
    (by omega) i j

/-- At every nonzero point `x`, the symmetry axis included, the frame components of the
velocity derivative are the values of the gradient tables at the compactified radius
`arctan (‖x‖ / s)` and the polar angle of `x`. The scale is positive (`hs`) because only then
does `arctan (‖x‖ / s)` lie in `(0, π/2)`, where the compactified radius parametrizes the
positive radii. -/
theorem frame_fderiv_cartesianVelocity (hs : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0) (i j : Fin 3) :
    ⟪frame (polarAngle x) (azimuthalAngle x) i,
      fderiv ℝ B.cartesianVelocity x (frame (polarAngle x) (azimuthalAngle x) j)⟫ =
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos hn hs), Real.arctan_lt_pi_div_two _⟩
  have hr : B.scale * Real.tan (Real.arctan (‖x‖ / B.scale)) = ‖x‖ := by
    rw [Real.tan_arctan, mul_div_cancel₀ _ hs.ne']
  refine frame_fderiv_eq_of_meridian hx ((B.contDiffAt_cartesianVelocity hx).of_le (by simp))
    ((B.gradientTrig i j).continuous_eval_θ _).continuousAt i j fun t ht ↦ ?_
  have h := B.inner_frame_fderiv_cartesianVelocity_point hs hβ ht (azimuthalAngle x) i j
  rwa [hr] at h

end CandidateCoefficients

end NavierStokes.SpectralProfile
