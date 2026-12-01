/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityQuotient
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeCheck

/-!
# Origin cancellation in the derivative of `F'/x`

Writing `Q=P/x` and `C=c+U/x` expresses the regular normalized second residual
as `U''' Q + U'' Q' - C' P'' - C P'''`. The small interior jump logarithms
multiply `Q`; they are not divided by an additional power of the coordinate.
The functions here are the frozen candidate and its Hilbert velocity.
-/

@[expose] public noncomputable section

open Set DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- Exact divided-jet cancellation in the regular part of `(F'/x)'`. -/
theorem normalizedRegularResidualSecond_eq (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    normalizedRegularResidualSecond i x =
      regularVelocityThird x * dividedCandidatePanel i x +
        deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
          deriv (dividedCandidatePanel i) x -
        deriv dividedCandidateVelocity x *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x -
        (candidateNormalization + dividedCandidateVelocity x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval
            x := by
  have hx0 : x ≠ 0 := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    linarith [hx.1]
  have hq := (Polynomial.hasDerivAt
    (profilePanel GlobalReplay.candidateSlopes i) x).fun_div (hasDerivAt_id x) hx0
  have hqd : deriv (dividedCandidatePanel i) x =
      ((profilePanel GlobalReplay.candidateSlopes i).derivative.eval x * x -
        (profilePanel GlobalReplay.candidateSlopes i).eval x) / x ^ 2 := by
    unfold dividedCandidatePanel
    simpa only [id_eq, mul_one] using hq.deriv
  rw [normalizedRegularResidualSecond, (hasDerivAt_candidatePanelResidual i hx).deriv,
    hqd, (hasDerivAt_dividedCandidateVelocity hx0).deriv]
  unfold regularResidualSecond dividedCandidatePanel dividedCandidateVelocity
  cas using hx0

/-- The quotient derivative includes precisely the profile-divided jump error. -/
theorem hasDerivAt_normalized_residual_derivative (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (fun y ↦ deriv (candidatePanelResidual i) y / y)
      (normalizedRegularResidualSecond i x +
        candidateThirdBoundaryError x / Real.pi * dividedCandidatePanel i x) x := by
  have hx0 : x ≠ 0 := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    linarith [hx.1]
  have h := ((hasDerivAt_deriv_candidatePanelResidual i hx).differentiableAt.hasDerivAt).div
    (hasDerivAt_id x) hx0
  rw [deriv_candidatePanelResidual_second_eq i hx] at h
  convert h using 1
  · rfl
  · unfold normalizedRegularResidualSecond dividedCandidatePanel
    simp only [id_eq]
    cas using hx0

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
