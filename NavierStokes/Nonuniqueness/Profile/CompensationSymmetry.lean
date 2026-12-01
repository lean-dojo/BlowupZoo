/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation
public import NavierStokes.Nonuniqueness.Profile.CompensationAngularReflection
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import PDE.CoordinateSystems.Spherical.AxisymmetricIntegration
public import PDE.CoordinateSystems.Spherical.Symmetry

/-!
# Symmetry of the compensation operator

The stored compensation matrix lives in the spherical frame and depends only on the radius and
the polar angle. Its angular modes have the source's equatorial parity, so the entries `A₁₂`
and `A₂₃` change sign under `θ ↦ π - θ` and the others do not
(`CompensationCoefficients.sphericalMatrix_pi_sub`). Since the frame turns with the azimuthal
angle, the Cartesian operator `Q(x)` of any compensation candidate, in particular of
`publishedCompensation`, satisfies `Q(R x) = R Q(x) R⁻¹` off the symmetry axis for every rotation
`R` about the axis (`CompensationCoefficients.cartesianOperator_axialRotation`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical

set_option linter.missingDocs true

/-- The stored compensation entries have the source's equatorial parity. -/
theorem CompensationCoefficients.sphericalEntry_pi_sub {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (r θ : ℝ) :
    Q.sphericalEntry slot r (Real.pi - θ) =
      compensationAngularReflectionSign slot * Q.sphericalEntry slot r θ := by
  unfold CompensationCoefficients.sphericalEntry
  split_ifs
  · simp only [CompensationCoefficients.normalizedEntry, compensationAngularMode_pi_sub,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp

/-- The frame matrix at the supplementary polar angle is conjugated by `diag(1, -1, 1)`. -/
theorem CompensationCoefficients.sphericalMatrix_pi_sub {M L : ℕ}
    (Q : CompensationCoefficients M L) (r θ : ℝ) (i j : Fin 3) :
    Q.sphericalMatrix r (Real.pi - θ) i j =
      (![1, -1, 1] : Fin 3 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j * Q.sphericalMatrix r θ i j := by
  simp only [CompensationCoefficients.sphericalMatrix, symmetricMatrixFromSix,
    Q.sphericalEntry_pi_sub]
  fin_cases i <;> fin_cases j <;> simp [compensationAngularReflectionSign]

/-- Off the axis, the Cartesian compensation operator is equivariant under rotations about the
axis: `Q(R x) = R Q(x) R⁻¹`. -/
theorem CompensationCoefficients.cartesianOperator_axialRotation {M L : ℕ}
    (Q : CompensationCoefficients M L) (α : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) (v : ℝ^3) :
    Q.cartesianOperator (axialRotation α x) v =
      axialRotation α (Q.cartesianOperator x ((axialRotation α).symm v)) := by
  have h := matrixInFrame_conj (axialRotation α) (fun _ ↦ 1)
    (fun k ↦ by rw [one_smul]; exact frame_azimuthalAngle_axialRotation (polarAngle x) α hx k)
    (A := Q.sphericalMatrix ‖x‖ (polarAngle x)) (fun i j ↦ by ring) v
  have hp : polarAngle (axialRotation α x) = polarAngle x := by
    rw [axialRotation_apply, polarAngle_axisRotation]
  rw [CompensationCoefficients.cartesianOperator, hp,
    LinearIsometryEquiv.norm_map, h]
  rfl

end NavierStokes.SpectralProfile
