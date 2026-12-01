/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.DiffusionIntegrability
public import NavierStokes.Nonuniqueness.Profile.DriftIntegrability
public import NavierStokes.Nonuniqueness.Profile.TransportIntegrability
public import NavierStokes.Nonuniqueness.Profile.PressureConvention
import PDE.FDeriv.Laplacian.Continuity

/-!
# Whole-space residual of the exact reconstructed stationary candidate

The residual in Hou–Wang–Yang Assumption 1 is
`-½ (U + x·∇U) + (U·∇)U - ΔU + ∇P`. Each full term belongs to `L²` after the
self-similar drift cancellation. The small quantitative residual norm remains
a separate numerical certificate. Here `P` is the negative of the stored
pressure evaluator, as required by the source notebook's subtraction of
the positive-gradient linear operator. The residual is continuous at every nonzero point,
the symmetry axis included (`continuousAt_stationaryResidual`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Assumption 1: the residual `E_U` of the first equation.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace
open scoped ENNReal

/-- The actual stationary self-similar momentum residual, with the source sign convention. -/
def CandidateCoefficients.stationaryResidual {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ^3 :=
  (-(1 / 2) : ℝ) • velocityDrift B.cartesianVelocity x +
    PDE.advectiveDerivative B.cartesianVelocity B.cartesianVelocity x -
      PDE.laplacian B.cartesianVelocity x + gradient B.cartesianPaperPressure x

/-- The paper-convention residual agrees with the source's subtraction of the stored pressure. -/
theorem CandidateCoefficients.stationaryResidual_eq_stored_pressure {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) :
    B.stationaryResidual x =
      (-(1 / 2) : ℝ) • velocityDrift B.cartesianVelocity x +
        PDE.advectiveDerivative B.cartesianVelocity B.cartesianVelocity x -
          PDE.laplacian B.cartesianVelocity x - gradient B.cartesianPressure x := by
  simp only [stationaryResidual, gradient_cartesianPaperPressure, sub_eq_add_neg]

/-- The full stationary candidate residual belongs to whole-space `L²`. -/
theorem CandidateCoefficients.memLp_two_stationaryResidual {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp B.stationaryResidual 2 volume := by
  have hp : MemLp (gradient B.cartesianPaperPressure) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      B.memLp_two_gradient_cartesianPaperPressure hscale
  exact (((B.memLp_two_velocityDrift hscale).const_smul (-(1 / 2) : ℝ)).add
    (B.memLp_two_advectiveDerivative_cartesianVelocity hscale)).sub
    (B.memLp_two_laplacian_cartesianVelocity hscale) |>.add hp

/-- The stationary residual is continuous away from the origin, including on the axis. -/
theorem CandidateCoefficients.continuousAt_stationaryResidual {M L : ℕ}
    (B : CandidateCoefficients M L) {y : ℝ^3} (hy : y ≠ 0) :
    ContinuousAt B.stationaryResidual y := by
  have hu := B.contDiffAt_cartesianVelocity hy
  have hD : ContinuousAt (fderiv ℝ B.cartesianVelocity) y := hu.continuousAt_fderiv (by simp)
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPaperPressure y :=
    (B.contDiffAt_cartesianPressure hy).neg
  have hG : ContinuousAt (gradient B.cartesianPaperPressure) y :=
    (InnerProductSpace.toDual ℝ (ℝ^3)).symm.continuous.continuousAt.comp
      (hP.continuousAt_fderiv (by simp))
  have hu2 : ContDiffAt ℝ 2 B.cartesianVelocity y := hu.of_le (by simp)
  have hL : ContinuousAt (PDE.laplacian B.cartesianVelocity) y :=
    hu2.continuousAt_coordinate_laplacian
  have hdrift : ContinuousAt (velocityDrift B.cartesianVelocity) y :=
    hu.continuousAt.add (hD.clm_apply continuousAt_id)
  have hadv : ContinuousAt
      (fun x ↦ PDE.advectiveDerivative B.cartesianVelocity B.cartesianVelocity x) y :=
    hD.clm_apply hu.continuousAt
  exact (((hdrift.const_smul (-(1 / 2) : ℝ)).add hadv).sub hL).add hG

end NavierStokes.SpectralProfile
