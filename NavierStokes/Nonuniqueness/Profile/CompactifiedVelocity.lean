/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.Pressure

/-!
# The finite candidate as a compactified axisymmetric field

The physical frame components of a finite candidate at radius `r = s tan β` and polar angle `θ`
are `cos β` times the velocity tables at `(β, θ)`, and the stored pressure is `cos β` times the
pressure table. Off the symmetry axis the Cartesian velocity and pressure therefore agree, near
each point, with `CompactifiedTrig.field` and `CompactifiedTrig.pressureField` of the candidate's
tables (`cartesianVelocity_eventuallyEq`, `cartesianPressure_eventuallyEq`), so they have the
derivatives computed in `CompactifiedTrigFrame`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open CompactifiedTrig
open scoped Topology

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- The spherical velocity is the compactified profile of the velocity tables. -/
theorem sphericalVelocity_eq_compactifiedProfile :
    B.sphericalVelocity = compactifiedProfile B.scale (profile B.velocityTrig) := by
  funext r θ k
  fin_cases k <;>
    simp [sphericalVelocity, compactifiedProfile, profile, velocityTrig,
      eval_radialTrig, eval_polarTrig, eval_swirlTrig]

/-- The stored physical pressure is the compactified profile of the pressure table. -/
theorem physicalPressure_eq_compactifiedProfile :
    B.physicalPressure = compactifiedProfile B.scale (pressureProfile B.pressureTrig) := by
  funext r θ
  simp [physicalPressure, compactifiedProfile, pressureProfile, eval_pressureTrig]

/-- At a point of positive radius the Cartesian velocity has the frame components of the
compactified profile. -/
theorem cartesianVelocity_point_eq_frameVector {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (point r θ φ) =
      frameVector θ φ (compactifiedProfile B.scale (profile B.velocityTrig) r θ) := by
  rw [B.cartesianVelocity_point hr, frameVector_apply, ← sphericalVelocity_eq_compactifiedProfile]

/-- Off the symmetry axis the Cartesian candidate agrees, near the point, with the axisymmetric
field of its velocity tables. -/
theorem cartesianVelocity_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianVelocity =ᶠ[𝓝 x] field B.scale B.velocityTrig :=
  eventuallyEq_axisymmetricField (fun _ θ φ hr _ ↦ B.cartesianVelocity_point_eq_frameVector hr θ φ)
    hx

/-- Off the symmetry axis the stored Cartesian pressure agrees, near the point, with the
axisymmetric function of its pressure table. -/
theorem cartesianPressure_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianPressure =ᶠ[𝓝 x] pressureField B.scale B.pressureTrig :=
  eventuallyEq_axisymmetricFunction (fun _ θ _ hr _ ↦ by
    rw [B.cartesianPressure_point hr, physicalPressure_eq_compactifiedProfile]) hx

end CandidateCoefficients

end NavierStokes.SpectralProfile
