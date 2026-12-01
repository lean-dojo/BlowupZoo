/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.HessianSobolev
public import NavierStokes.Nonuniqueness.Profile.LinearizedResidual

/-!
# Linearized residuals of decaying finite-rank fields

A decaying finite-rank field with positive scale satisfies the bounds of a decaying field: it
is continuous, square integrable, smooth off the origin, its derivative has the majorant
`C (1+‖x‖)⁻³` and its Hessian is square integrable. At a reconstructed profile with positive
scale its drift, Laplacian and both transport terms are therefore square integrable, and so is
its linearized velocity residual for every real spectral parameter. The `L²` class of the
residual and its Leray projection are those of the general construction.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory IncompressibleFlow SobolevSpace
open NavierStokes.SpectralProfile (DecayingFieldBounds)

namespace DecayingCoefficients

variable {M L N K : ℕ} (B : DecayingCoefficients M L)
  (A : NavierStokes.SpectralProfile.CandidateCoefficients N K)
  (hscale : 0 < B.scale) (hbase : 0 < A.scale) (eigenvalue : ℝ)

include hscale in
/-- A decaying finite-rank field satisfies the bounds of a decaying field. -/
theorem decayingFieldBounds : DecayingFieldBounds B.cartesianVelocity where
  continuous := B.continuous_cartesianVelocity
  memLp_two := B.memLp_two_cartesianVelocity hscale
  fderiv_bound := B.exists_one_add_norm_cube_bound_fderiv_cartesianVelocity hscale
  contDiffAt hx := (B.contDiffAt_cartesianVelocity hx).of_le (by simp)
  memLp_two_hessian := B.memLp_two_hessian_cartesianVelocity hscale

/-- The linearized velocity residual of the field at the profile `A`. -/
def linearizedVelocityResidual : ℝ^3 → ℝ^3 :=
  NavierStokes.SpectralProfile.linearizedVelocityResidual A.cartesianVelocity
    B.cartesianVelocity eigenvalue

include hscale hbase in
/-- The linearized velocity residual has finite energy for every real spectral parameter. -/
theorem memLp_two_linearizedVelocityResidual :
    MemLp (B.linearizedVelocityResidual A eigenvalue) 2 volume :=
  NavierStokes.SpectralProfile.memLp_two_linearizedVelocityResidual (A.baseFieldBounds hbase)
    (B.decayingFieldBounds hscale) eigenvalue

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
