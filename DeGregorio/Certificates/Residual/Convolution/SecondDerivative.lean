/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ResidualVariation
public import DeGregorio.Certificates.Residual.Panels.ThirdDerivative

/-!
# The residual second derivative on each spline panel

The derivative remainder must preserve the cancellation among four terms.
The third velocity jet includes the second-jet jump logarithms and the rational
support term. The formula holds for any slope vector, so it applies to the
rounded candidate, which satisfies the exact spline equations only approximately.
-/

@[expose] public section

noncomputable section

open Filter Set DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual.Convolution

/-- The second residual derivative, including all third-velocity boundary terms. -/
theorem hasDerivAt_deriv_candidatePanelResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (deriv (candidatePanelResidual i))
      ((velocityThirdSource GlobalReplay.candidateSlopes x +
            velocityThirdBoundary GlobalReplay.candidateSlopes x) / Real.pi *
          (profilePanel GlobalReplay.candidateSlopes i).eval x +
        deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x -
        (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x -
        (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative.eval x)
      x := by
  let p := profilePanel GlobalReplay.candidateSlopes i
  let u := interpolatedVelocity GlobalReplay.candidateSlopes
  have huc := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
  have hu : HasDerivAt u (deriv u x) x := (huc.differentiable_one x).hasDerivAt
  have hb := ((hasDerivAt_id x).const_mul candidateNormalization).fun_add hu
  have h := ((hasDerivAt_velocityCurvature GlobalReplay.candidateSlopes i hx).mul
    (p.hasDerivAt x)).sub (hb.mul (p.derivative.derivative.hasDerivAt x))
  have heq : deriv (candidatePanelResidual i) =ᶠ[𝓝 x]
      (fun y ↦ deriv (deriv u) y * p.eval y -
        (candidateNormalization * y + u y) * p.derivative.derivative.eval y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_candidatePanelResidual i hy).deriv
  have h' := h.congr_of_eventuallyEq heq
  simpa only [id_eq, mul_one, sub_add_eq_sub_sub] using h'

end DeGregorio.Certificates.Residual.Convolution
