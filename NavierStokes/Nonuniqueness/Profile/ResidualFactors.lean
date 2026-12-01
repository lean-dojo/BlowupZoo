/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualTrig

/-!
# Values of the residual tables in terms of their factor tables

The radial, polar and azimuthal residual tables of a candidate take, at every `(β, θ)`, the
values of the drift, convection, Laplacian and pressure formulas of `CompactifiedTrig` applied
to the velocity and pressure tables: polynomials in the values of the velocity tables, their
derivatives in `β` and `θ`, the quotient tables by `sin β` and `sin θ`, and `sin` and `cos` of
the two angles (`eval_residualTrig_zero`, `eval_residualTrig_one`, `eval_residualTrig_two`).
The residual certificate evaluates these polynomials at the quadrature nodes from the values of
the factor tables.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 CompactifiedTrig

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- The radial residual table in terms of the factor tables. -/
theorem eval_residualTrig_zero (β θ : ℝ) : (B.residualTrig 0).eval β θ =
    -(1 / 2) * (Real.sin β * Real.cos β * (B.velocityTrig 0).eval β θ +
      Real.sin β ^ 2 * (B.velocityTrig 0).dβ.eval β θ) +
    1 / B.scale * (Real.sin β * Real.cos β * (B.velocityTrig 0).eval β θ *
        (Real.cos β * (B.velocityTrig 0).dβ.eval β θ -
          Real.sin β * (B.velocityTrig 0).eval β θ) +
      Real.cos β * ((B.velocityTrig 1).eval β θ * (B.velocityTrig 0).dθ.eval β θ -
        (B.velocityTrig 1).eval β θ * (B.velocityTrig 1).eval β θ -
        (B.velocityTrig 2).eval β θ * (B.velocityTrig 2).eval β θ)) -
    1 / B.scale ^ 2 * (-3 * Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 0).eval β θ +
      (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) *
        (B.velocityTrig 0).dβ.eval β θ +
      Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 0).dβ.dβ.eval β θ) -
    1 / B.scale ^ 2 * Real.cos β *
      (2 * Real.cos θ * (radialDθDivSinβθ B.velocityTrig).eval β θ +
        Real.sin θ * (radialDθDivSinβθ B.velocityTrig).dθ.eval β θ -
        2 * (divSinβ (B.velocityTrig 0)).eval β θ -
        4 * Real.cos θ * (polarDivSinβθ B.velocityTrig).eval β θ -
        2 * Real.sin θ * (polarDivSinβθ B.velocityTrig).dθ.eval β θ) -
    1 / B.scale * (Real.sin β * Real.cos β * B.pressureTrig.dβ.eval β θ -
      Real.sin β ^ 2 * B.pressureTrig.eval β θ) := by
  rw [eval_residualTrig, eval_drift _ _ _ (by omega) (by omega),
    eval_convection_zero _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_zero _ _ _ _ (by omega) (by omega),
    eval_pressureGradient_zero _ _ _ _ (by omega) (by omega)]

/-- The polar residual table in terms of the factor tables. -/
theorem eval_residualTrig_one (β θ : ℝ) : (B.residualTrig 1).eval β θ =
    -(1 / 2) * (Real.sin β * Real.cos β * (B.velocityTrig 1).eval β θ +
      Real.sin β ^ 2 * (B.velocityTrig 1).dβ.eval β θ) +
    1 / B.scale * (Real.sin β * Real.cos β * (B.velocityTrig 0).eval β θ *
        (Real.cos β * (B.velocityTrig 1).dβ.eval β θ -
          Real.sin β * (B.velocityTrig 1).eval β θ) +
      Real.cos β * ((B.velocityTrig 1).eval β θ * (B.velocityTrig 1).dθ.eval β θ +
        (B.velocityTrig 1).eval β θ * (B.velocityTrig 0).eval β θ -
        Real.cos θ * (B.velocityTrig 2).eval β θ * (swirlDivSinθ B.velocityTrig).eval β θ)) -
    1 / B.scale ^ 2 * (-3 * Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 1).eval β θ +
      (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) *
        (B.velocityTrig 1).dβ.eval β θ +
      Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 1).dβ.dβ.eval β θ) -
    1 / B.scale ^ 2 * Real.cos β *
      (-2 * Real.sin θ * (polarDivSinβθ B.velocityTrig).eval β θ +
        3 * Real.cos θ * (polarDivSinβθ B.velocityTrig).dθ.eval β θ +
        Real.sin θ * (polarDivSinβθ B.velocityTrig).dθ.dθ.eval β θ +
        2 * (divSinβ (B.velocityTrig 0)).dθ.eval β θ) -
    1 / B.scale * B.pressureTrig.dθ.eval β θ := by
  rw [eval_residualTrig, eval_drift _ _ _ (by omega) (by omega),
    eval_convection_one _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_one _ _ _ _ (by omega) (by omega),
    eval_pressureGradient_one _ _ _ _ (by omega) (by omega)]

/-- The azimuthal residual table in terms of the factor tables. -/
theorem eval_residualTrig_two (β θ : ℝ) : (B.residualTrig 2).eval β θ =
    -(1 / 2) * (Real.sin β * Real.cos β * (B.velocityTrig 2).eval β θ +
      Real.sin β ^ 2 * (B.velocityTrig 2).dβ.eval β θ) +
    1 / B.scale * (Real.sin β * Real.cos β * (B.velocityTrig 0).eval β θ *
        (Real.cos β * (B.velocityTrig 2).dβ.eval β θ -
          Real.sin β * (B.velocityTrig 2).eval β θ) +
      Real.cos β * ((B.velocityTrig 1).eval β θ * (B.velocityTrig 2).dθ.eval β θ +
        (B.velocityTrig 2).eval β θ * (B.velocityTrig 0).eval β θ +
        Real.cos θ * (swirlDivSinθ B.velocityTrig).eval β θ * (B.velocityTrig 1).eval β θ)) -
    1 / B.scale ^ 2 * (-3 * Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 2).eval β θ +
      (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) *
        (B.velocityTrig 2).dβ.eval β θ +
      Real.sin β * Real.cos β ^ 3 * (B.velocityTrig 2).dβ.dβ.eval β θ) -
    1 / B.scale ^ 2 * Real.cos β *
      (-2 * Real.sin θ * (swirlDivSinβθ B.velocityTrig).eval β θ +
        3 * Real.cos θ * (swirlDivSinβθ B.velocityTrig).dθ.eval β θ +
        Real.sin θ * (swirlDivSinβθ B.velocityTrig).dθ.dθ.eval β θ) - 0 := by
  rw [eval_residualTrig, eval_drift _ _ _ (by omega) (by omega),
    eval_convection_two _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_two _ _ _ _ (by omega) (by omega), eval_pressureGradient_two]

end NavierStokes.SpectralProfile.CandidateCoefficients
