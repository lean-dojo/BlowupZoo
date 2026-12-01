/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.DecayingTrig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Pressure
public import NavierStokes.Nonuniqueness.Profile.CompactifiedVelocity

/-!
# Decaying finite-rank fields as compactified axisymmetric fields

The physical frame components of a decaying finite-rank field at radius `r = s tan β` and polar
angle `θ` are `cos β` times its velocity tables at `(β, θ)`. Off the symmetry axis the Cartesian
velocity therefore agrees, near each point, with `CompactifiedTrig.field` of the tables
(`cartesianVelocity_eventuallyEq`), and the stored pressure with the pressure field of the
profile-layout table (`cartesianPressure_eventuallyEq`). The frame matrix of the velocity derivative
is the gradient table at every nonzero point (`frame_fderiv_cartesianVelocity`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open SpectralProfile.CompactifiedTrig Set
open scoped Topology RealInnerProductSpace BigOperators

variable {M L : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- The spherical velocity is the compactified profile of the velocity tables. -/
theorem sphericalVelocity_eq_compactifiedProfile :
    B.sphericalVelocity = compactifiedProfile B.scale (profile B.velocityTrig) := by
  funext r θ k
  fin_cases k <;>
    simp [sphericalVelocity, compactifiedProfile, profile, velocityTrig,
      eval_radialTrig, eval_polarTrig, eval_swirlTrig]

/-- At a point of positive radius the Cartesian velocity has the frame components of the
compactified profile. -/
theorem cartesianVelocity_point_eq_frameVector {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (point r θ φ) =
      frameVector θ φ (compactifiedProfile B.scale (profile B.velocityTrig) r θ) := by
  rw [B.cartesianVelocity_point hr, frameVector_apply, ← sphericalVelocity_eq_compactifiedProfile]

/-- Off the symmetry axis the Cartesian field agrees, near the point, with the axisymmetric
field of its velocity tables. -/
theorem cartesianVelocity_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianVelocity =ᶠ[𝓝 x] field B.scale B.velocityTrig :=
  eventuallyEq_axisymmetricField (fun _ θ φ hr _ ↦ B.cartesianVelocity_point_eq_frameVector hr θ φ)
    hx

/-- The stored pressure as a table of the profile layout, degree `(2M + 1, 2L)`. -/
def pressureTrig : TrigPoly2 (2 * M + 1) (2 * L) ℝ := B.pressureCoefficients.pressureTrig

/-- Off the symmetry axis the stored Cartesian pressure agrees, near the point, with the
axisymmetric function of its pressure table. -/
theorem cartesianPressure_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianPressure =ᶠ[𝓝 x] pressureField B.scale B.pressureTrig :=
  B.pressureCoefficients.cartesianPressure_eventuallyEq hx

/-! ### The derivative -/

/-- The frame matrix of the velocity derivative as tables in `(β, θ)`: entry `(i, j)` is
`⟪e_i, (Dφ) e_j⟫`, in the frame order radial, polar, azimuthal. -/
def gradientTrig : Fin 3 → Fin 3 → TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ :=
  SpectralProfile.CompactifiedTrig.gradient B.scale B.velocityTrig

/-- At the point of compactified radius `β ∈ (0, π/2)` and polar angle `θ ∈ (0, π)` the frame
components of the velocity derivative are the values of the gradient tables. -/
theorem inner_frame_fderiv_cartesianVelocity_point (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
      (frame θ φ j)⟫ = (B.gradientTrig i j).eval β θ := by
  rw [(B.cartesianVelocity_eventuallyEq
    (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ)).fderiv_eq]
  exact inner_frame_fderiv_field hs hβ hθ φ B.velocityTrig_supported (by omega) (by omega) i j

/-- At every nonzero point `x`, the symmetry axis included, the frame components of the
velocity derivative are the values of the gradient tables at `(arctan (‖x‖ / s), θ(x))`. -/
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

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
