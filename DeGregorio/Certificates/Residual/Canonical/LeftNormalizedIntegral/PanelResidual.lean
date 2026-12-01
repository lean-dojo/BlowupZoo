/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Deriv.ProductRules
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJets
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.VelocityBounds

/-!
# The cancellation-preserving normalized residual on each panel

Writing the profile and velocity as `x p` and `x V` gives
`F / x² = V' p - (c + V) p'`. Its first derivative has only two terms.
The second derivative is taken inside the panel; no derivative across a
second-profile-jet jump is assumed.
-/

@[expose] public noncomputable section

open Filter Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The normalized panel residual in divided velocity and profile variables. -/
def dividedCandidatePanelResidual (i : Fin 8000) (x : ℝ) : ℝ :=
  deriv dividedCandidateVelocity x * dividedCandidatePanel i x -
    (candidateNormalization + dividedCandidateVelocity x) * deriv (dividedCandidatePanel i) x

/-- The divided-variable formula is exactly the panel residual divided by `x²`. -/
private theorem dividedCandidatePanelResidual_eq (i : Fin 8000) {x : ℝ} (hx : x ≠ 0) :
    dividedCandidatePanelResidual i x = candidatePanelResidual i x / x ^ 2 := by
  have hp := ((profilePanel GlobalReplay.candidateSlopes i).hasDerivAt x).div
    (hasDerivAt_id x) hx
  change HasDerivAt (dividedCandidatePanel i) _ x at hp
  rw [dividedCandidatePanelResidual, hp.deriv,
    (hasDerivAt_dividedCandidateVelocity hx).deriv]
  unfold dividedCandidatePanel dividedCandidateVelocity candidatePanelResidual
  have halg (u u₁ p p₁ c : ℝ) :
      (x * u₁ - u) / x ^ 2 * (p / x) -
        (c + u / x) * ((p₁ * x - p * 1) / x ^ 2) =
      ((c + u₁) * p - (c * x + u) * p₁) / x ^ 2 := by cas using hx
  exact halg _ _ _ _ _

/-- On the closed panel the divided formula gives the assembled normalized candidate. -/
theorem dividedCandidatePanelResidual_eq_normalized (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) (hx0 : x ≠ 0) :
    dividedCandidatePanelResidual i x = candidateLeftNormalizedResidual x := by
  rw [dividedCandidatePanelResidual_eq i hx0, candidateLeftNormalizedResidual_eq_panel i hx]

/-- The cross terms cancel from the first normalized residual derivative. -/
theorem hasDerivAt_dividedCandidatePanelResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (-10 : ℝ) 10) (hx0 : x ≠ 0) :
    HasDerivAt (dividedCandidatePanelResidual i)
      (deriv (deriv dividedCandidateVelocity) x * dividedCandidatePanel i x -
        (candidateNormalization + dividedCandidateVelocity x) *
          deriv (deriv (dividedCandidatePanel i)) x) x := by
  have hv := (hasDerivAt_dividedCandidateVelocity hx0).differentiableAt.hasDerivAt
  have hv' := (hasDerivAt_deriv_dividedCandidateVelocity hx hx0).differentiableAt.hasDerivAt
  have hp := (hasDerivAt_dividedCandidatePanel i hx0).differentiableAt.hasDerivAt
  have hp' := (hasDerivAt_deriv_dividedCandidatePanel i hx0).differentiableAt.hasDerivAt
  exact hv'.mul_sub_mul_cancel (hv.const_add candidateNormalization) hp hp'

/-- Differentiating inside a panel retains all four curvature terms. -/
theorem hasDerivAt_deriv_dividedCandidatePanelResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (deriv (dividedCandidatePanelResidual i))
      (deriv (deriv (deriv dividedCandidateVelocity)) x * dividedCandidatePanel i x +
        deriv (deriv dividedCandidateVelocity) x * deriv (dividedCandidatePanel i) x -
        deriv dividedCandidateVelocity x * deriv (deriv (dividedCandidatePanel i)) x -
        (candidateNormalization + dividedCandidateVelocity x) *
          deriv (deriv (deriv (dividedCandidatePanel i))) x) x := by
  have hx0 : 0 < x := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact hl.trans_lt hx.1
  have hx10 : x < 10 := by
    have hr : referenceMesh.panelRight i ≤ 10 := by
      change referenceMesh.knot i.succ ≤ 10
      simpa only [referenceMesh_endpoints.2] using
        referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
    exact hx.2.trans_le hr
  have heq : deriv (dividedCandidatePanelResidual i) =ᶠ[𝓝 x] (fun y ↦
      deriv (deriv dividedCandidateVelocity) y * dividedCandidatePanel i y -
        (candidateNormalization + dividedCandidateVelocity y) *
          deriv (deriv (dividedCandidatePanel i)) y) := by
    filter_upwards [Ioo_mem_nhds hx0 hx10] with y hy
    exact (hasDerivAt_dividedCandidatePanelResidual i
      ⟨by linarith [hy.1], hy.2⟩ hy.1.ne').deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have hv := (hasDerivAt_dividedCandidateVelocity hx0.ne').differentiableAt.hasDerivAt
  have hv'' := (hasDerivAt_deriv_two_dividedCandidateVelocity i hx).differentiableAt.hasDerivAt
  have hp := (hasDerivAt_dividedCandidatePanel i hx0.ne').differentiableAt.hasDerivAt
  have hp'' := (hasDerivAt_deriv_two_dividedCandidatePanel i hx0.ne').differentiableAt.hasDerivAt
  convert (hv''.mul hp).sub ((hv.const_add candidateNormalization).mul hp'') using 1
  ring

/-- The midpoint slope is the slope of its cancelling panel extension. -/
theorem deriv_dividedCandidatePanelResidual_midpoint (i : Fin 8000) :
    deriv (dividedCandidatePanelResidual i) (referenceMidpointQ i) =
      deriv candidateLeftNormalizedResidual (referenceMidpointQ i) := by
  have hm := referenceMidpoint_mem_panel i
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
  have hx0 : x ≠ 0 := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact (hl.trans_lt hx.1).ne'
  exact dividedCandidatePanelResidual_eq_normalized i (Ioo_subset_Icc_self hx) hx0

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
