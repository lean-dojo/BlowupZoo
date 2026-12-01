/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Scaling

/-!
# Scalar multiples of odd finite-rank fields

For a real number `c`, `c • B` multiplies the radial, swirl and pressure arrays of
`B : OddCoefficients M L` by `c` and keeps the scale. Its Cartesian velocity and pressure, its
linearized velocity residual and its velocity-pressure residual at any base are `c` times those of
`B` (`cartesianVelocity_smul`, `cartesianPressure_smul`, `linearizedVelocityResidual_smul`,
`linearizedPressureResidual_smul`). Every theorem about odd fields applies to `c • B` itself, whose
scale is that of `B`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode divergenceCoefficients
  divergenceCoefficients_smul physicalRadialMode_smul)

/-- The odd cosine coefficients of a column are linear in the column. -/
theorem radialCosineCoefficients_smul (c : ℝ) {N : ℕ} (l : ℕ) (v : Fin N → ℝ) :
    radialCosineCoefficients l (c • v) = c • radialCosineCoefficients l v := by
  simp only [radialCosineCoefficients, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- An odd physical radial factor is linear in its column. -/
theorem physicalOddRadialMode_smul (c : ℝ) {N : ℕ} (scale : ℝ) (l : ℕ) (v : Fin N → ℝ) :
    physicalOddRadialMode scale l (c • v) = fun r ↦ c * physicalOddRadialMode scale l v r := by
  rw [physicalOddRadialMode, radialCosineCoefficients_smul, physicalRadialMode_smul]
  rfl

/-- The odd polar overwrite of a column is linear in the column. -/
theorem oddPolarCoefficients_smul (c : ℝ) {N L : ℕ} (v : Fin N → ℝ) (l : Fin L) :
    oddPolarCoefficients (c • v) l = c • oddPolarCoefficients v l := by
  simp only [oddPolarCoefficients, oddDivergenceCoefficients]
  split_ifs
  · rw [divergenceCoefficients_smul, smul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring_nf

namespace OddCoefficients

variable {M L : ℕ}

/-- Multiplication of the radial, swirl and pressure arrays by a real number, with the scale
kept. -/
instance : SMul ℝ (OddCoefficients M L) where
  smul c B :=
    { scale := B.scale, radial := c • B.radial, swirl := c • B.swirl,
      pressure := c • B.pressure }

variable (c : ℝ) (B : OddCoefficients M L)

/-- Scaling an odd field changes its amplitudes while preserving its spatial scale. -/
@[simp] theorem smul_scale : (c • B).scale = B.scale := rfl

/-- Scalar multiplication scales the odd radial coefficient array. -/
@[simp] theorem smul_radial : (c • B).radial = c • B.radial := rfl

/-- Scalar multiplication scales the odd swirl coefficient array. -/
@[simp] theorem smul_swirl : (c • B).swirl = c • B.swirl := rfl

/-- Scalar multiplication scales the odd pressure coefficient array. -/
@[simp] theorem smul_pressure : (c • B).pressure = c • B.pressure := rfl

/-- The Cartesian velocity of `c • B` is `c` times that of `B`. -/
theorem cartesianVelocity_smul : (c • B).cartesianVelocity = c • B.cartesianVelocity := by
  funext x
  simp only [cartesianVelocity, cartesianMeridionalMode, cartesianAzimuthalMode, Pi.smul_apply,
    Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← PDE.FDeriv.Spherical.meridionalField_const_mul,
    ← PDE.FDeriv.Spherical.azimuthalField_const_mul]
  congr 2
  · exact physicalOddRadialMode_smul c _ _ (fun m ↦ B.radial m l)
  · rw [show (fun k ↦ (c • B).radial k l) = c • fun k ↦ B.radial k l from rfl,
      oddPolarCoefficients_smul, physicalOddRadialMode_smul]
    rfl
  · exact physicalOddRadialMode_smul c _ _ (fun m ↦ B.swirl m l)

/-- The Cartesian pressure of `c • B` is `c` times that of `B`. -/
theorem cartesianPressure_smul : (c • B).cartesianPressure = c • B.cartesianPressure := by
  funext x
  simp only [cartesianPressure, cartesianPressureMode, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (fun m ↦ (c • B).pressure m l) = c • fun m ↦ B.pressure m l from rfl,
    physicalRadialMode_smul]
  simp only [smul_scale]
  ring

/-- The linearized velocity residual of `c • B` at any base is `c` times that of `B`. -/
theorem linearizedVelocityResidual_smul {N K : ℕ} (A : SpectralProfile.CandidateCoefficients N K)
    (eigenvalue : ℝ) :
    (c • B).linearizedVelocityResidual A eigenvalue =
      c • B.linearizedVelocityResidual A eigenvalue := by
  funext x
  simp only [linearizedVelocityResidual, SpectralProfile.linearizedVelocityResidual,
    cartesianVelocity_smul, stationaryVelocityLinearization_const_smul, Pi.smul_apply, smul_sub,
    smul_comm c eigenvalue]

/-- The velocity-pressure residual of `c • B` at any base is `c` times that of `B`. -/
theorem linearizedPressureResidual_smul {N K : ℕ}
    (A : SpectralProfile.CandidateCoefficients N K) (eigenvalue pressureMultiplier : ℝ) :
    (c • B).linearizedPressureResidual A eigenvalue pressureMultiplier =
      c • B.linearizedPressureResidual A eigenvalue pressureMultiplier := by
  funext x
  simp only [linearizedPressureResidual, linearizedVelocityResidual_smul, cartesianPressure_smul,
    gradient_const_smul_field, Pi.smul_apply, smul_add, smul_comm c pressureMultiplier]

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
