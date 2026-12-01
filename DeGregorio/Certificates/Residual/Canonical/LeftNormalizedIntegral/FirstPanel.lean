/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Derivative
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Derivative

/-!
# Exact origin coefficients of the rounded candidate

The candidate's quadratic coefficient is small but nonzero. Its odd reflection
therefore does not satisfy the canonical natural boundary equation exactly.
The quotient derivative below retains the velocity cancellation and this
quadratic coefficient; no smoothness of the candidate's odd second jet is assumed.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- Exact rational coefficients at the left endpoint of the first candidate panel. -/
theorem first_panel_coefficients :
    candidatePanelCoefficients 0 0 =
      ![0, -4503591359261759 / 4503599627370496,
        125 / 4503599627370496, 532655330625 / 70368744177664] := by
  cega [fast]

/-- The first candidate cubic, with its nonzero quadratic rounding term. -/
private theorem first_panel_eval (x : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes 0).eval x =
      (-4503591359261759 / 4503599627370496) * x +
        (125 / 4503599627370496) * x ^ 2 +
        (532655330625 / 70368744177664) * x ^ 3 := by
  have h := candidatePanelCoefficients_sound 0 0 0 x
  simpa [first_panel_coefficients, Fin.sum_univ_four] using h

/-- The first candidate first jet is determined by the same checked coefficients. -/
private theorem first_panel_deriv_eval (x : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes 0).derivative.eval x =
      (-4503591359261759 / 4503599627370496) +
        2 * (125 / 4503599627370496) * x +
        3 * (532655330625 / 70368744177664) * x ^ 2 := by
  have h := candidatePanelCoefficients_sound 1 0 0 x
  norm_num [first_panel_coefficients, differentiateCubicCoefficients, Fin.sum_univ_four] at h ⊢
  exact h

/-- The first candidate second jet includes the exact nonzero origin value. -/
private theorem first_panel_second_eval (x : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes 0).derivative.derivative.eval x =
      2 * (125 / 4503599627370496) +
        6 * (532655330625 / 70368744177664) * x := by
  have h := candidatePanelCoefficients_sound 2 0 0 x
  norm_num [first_panel_coefficients, differentiateCubicCoefficients,
    Function.iterate_succ_apply', Fin.sum_univ_four] at h ⊢
  exact h

/-- The first open cell's divided residual derivative preserves the linear velocity cancellation. -/
theorem hasDerivAt_normalized_firstPanel {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 800)) :
    HasDerivAt candidateLeftNormalizedResidual
      (((-4503591359261759 / 4503599627370496) +
          (125 / 4503599627370496) * x) *
        ((x ^ 2 * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
          2 * x * deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x +
          2 * interpolatedVelocity GlobalReplay.candidateSlopes x) / x ^ 3) +
        (532655330625 / 70368744177664) *
          (x * deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x -
            2 * (candidateNormalization +
              deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x))) x := by
  have hp : x ∈ Ioo (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
    simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot] using hx
  have h := hasDerivAt_candidateLeftNormalizedResidual 0 hp
  rw [(hasDerivAt_candidatePanelResidual 0 hp).deriv, candidatePanelResidual,
    first_panel_eval, first_panel_deriv_eval, first_panel_second_eval] at h
  rw [normalized_cubic_residual_derivative_identity _ _ _ _ _ _ _ _ hx.1.ne'] at h
  exact h

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
