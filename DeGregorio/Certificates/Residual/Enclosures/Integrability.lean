/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Residual

/-!
# Integrability and finite-panel decomposition of the squared residual

On each open panel the candidate profile and its derivative are polynomials.
Its velocity is globally continuously differentiable. Endpoint values can therefore
be discarded in integration, without assuming that candidate second jets match.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The continuous polynomial extension of the residual on a single panel. -/
def candidatePanelResidual (i : Fin 8000) (x : ℝ) : ℝ :=
  (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) *
      (profilePanel GlobalReplay.candidateSlopes i).eval x -
    (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
      (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x

/-- The polynomial panel residual is the residual on the open panel. -/
theorem candidateResidual_eq_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    candidateResidual x = candidatePanelResidual i x := by
  unfold candidateResidual candidatePanelResidual
  rw [interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i ⟨hx.1.le, hx.2.le⟩,
    deriv_interpolatedProfile_eq_panel GlobalReplay.candidateSlopes i hx]

/-- Each panel residual extension is globally continuous. -/
theorem continuous_candidatePanelResidual (i : Fin 8000) :
    Continuous (candidatePanelResidual i) := by
  have hu := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
  exact ((continuous_const.add (hu.continuous_deriv le_rfl)).mul
    (profilePanel GlobalReplay.candidateSlopes i).continuous).sub
    (((continuous_const.mul continuous_id).add hu.continuous).mul
      (profilePanel GlobalReplay.candidateSlopes i).derivative.continuous)

end DeGregorio.Certificates.Residual
