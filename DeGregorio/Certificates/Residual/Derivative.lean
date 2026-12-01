/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.OpenPanel

public import DeGregorio.Certificates.Residual.Enclosures.Integrability
public import DeGregorio.LinearStability.Evolution.NonlinearDerivative

/-!
# The residual derivative and its absolute interval enclosure

Inside a paper panel the exact cancellation is `F' = u'' f - (c x + u) f''`.
The curvature interval retains the support endpoint slope logarithm.
No second-jet matching assumption is imposed on the candidate.
-/

@[expose] public section

open Filter Set PDE.Analysis CAS.Splines CAS.Continuum
open RationalInterval
open scoped Topology

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The negative reflection of a positive open-panel point cannot be a paper knot. -/
private theorem neg_ne_referenceMesh_knot_of_mem_open_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) (k : Fin 8001) :
    -x ≠ referenceMesh.knot k := by
  have hnonneg (j : Fin 8001) : 0 ≤ referenceMesh.knot j := by
    simpa only [referenceMesh_endpoints.1] using
      referenceMesh.strictMono_knot.monotone (Fin.zero_le j)
  have hpos : 0 < x := (hnonneg i.castSucc).trans_lt hx.1
  exact ((neg_neg_of_pos hpos).trans_le (hnonneg k)).ne

/-- Differentiating the residual on an open panel gives the exact cancellation. -/
theorem hasDerivAt_candidateResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt candidateResidual
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
          (profilePanel GlobalReplay.candidateSlopes i).eval x -
        (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x) x := by
  have heq : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun z ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes z).deriv
  have hux : DifferentiableAt ℝ (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x := by
    rw [heq]
    exact (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes x
      (referenceMesh.ne_knot_of_mem_open_panel i hx)
      (neg_ne_referenceMesh_knot_of_mem_open_panel i hx)).differentiableAt
  have h := _root_.DeGregorio.LinearStability.hasDerivAt_cubicPanelResidual
    ((referenceInput GlobalReplay.candidateSlopes).toSpline referenceMesh) i
    (interpolatedVelocity GlobalReplay.candidateSlopes)
    (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))
    candidateNormalization _ x
    (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).differentiableAt.hasDerivAt
    hux.hasDerivAt
  have hp : HasDerivAt (candidatePanelResidual i)
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
          (profilePanel GlobalReplay.candidateSlopes i).eval x -
        (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x) x := by
    unfold candidatePanelResidual
    unfold _root_.DeGregorio.LinearStability.cubicPanelResidual at h
    simpa only [polynomialJet,
      HermiteData.toSpline, profilePanel, Function.iterate_succ_apply',
      Function.iterate_zero_apply] using h
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact candidateResidual_eq_panel i hy

end DeGregorio.Certificates.Residual
