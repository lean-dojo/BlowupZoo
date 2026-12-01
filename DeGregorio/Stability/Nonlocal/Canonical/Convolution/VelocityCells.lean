/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.CurvatureCells
public import DeGregorio.Certificates.Residual.Enclosures.MeanValue
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorCells

/-!
# Canonical velocity enclosures on closed continuum cells

The checked midpoint intervals propagate through the proved curvature bound.
Continuity includes the cell endpoints even though the curvature formula
excludes knots. The existing slope-error theorem then transfers both velocity
and first derivative from the frozen candidate to the canonical profile.

These enclosures cover the first 7999 panels. The last support panel still
requires the endpoint logarithm to be integrated explicitly.
-/

@[expose] public section

open Set PDE.Analysis CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The proved curvature range before the last support panel. -/
def interiorCurvatureRange : RationalInterval := ⟨⟨-3 / 2, 5 / 2⟩, by norm_num⟩

/-- First-derivative propagation from a checked midpoint. -/
def candidateFirstCell (i : Fin 8000) : RationalInterval :=
  meanValueCellInterval (candidateFirst i) interiorCurvatureRange
    (referencePanelCell i) (referenceMidpointQ i)

private theorem midpoint_memReal (i : Fin 8000) :
    (referencePanelCell i).MemReal (referenceMidpointQ i) := by
  simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc] using
    Curvature.referenceMidpoint_mem_panel i

private theorem cell_mem_iff (i : Fin 8000) (x : ℝ) :
    (referencePanelCell i).MemReal x ↔
      x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  simp only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc]

/-- The propagated interval contains the frozen first derivative on the whole closed cell. -/
private theorem candidateFirstCell_sound (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (candidateFirstCell i).MemReal
      (deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) := by
  apply meanValueCellInterval_sound (midpoint_memReal i) (candidateFirst_sound i)
    (contDiff_one_interpolatedVelocity
      GlobalReplay.candidateSlopes).continuous_deriv_one.continuousOn
    (f' := deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))) ?_ ?_ hx
  · intro y hy
    have hy' : y ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
      simpa only [referencePanelCell, panelLeftQ_cast, panelRightQ_cast] using hy
    have heq : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
        hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
      funext fun z ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes z).deriv
    rw [heq]
    exact (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes y
      (Curvature.referencePanel_ne_knot i hy')
      (Curvature.neg_referencePanel_ne_knot i hy')).differentiableAt.hasDerivAt
  · intro y hy
    have hy' : y ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
      simpa only [referencePanelCell, panelLeftQ_cast, panelRightQ_cast] using hy
    have h := Curvature.candidateCurvature_mem_cell i hi hy'
    simpa only [interiorCurvatureRange, MemReal, Rat.cast_div, Rat.cast_neg,
      Rat.cast_ofNat, mem_Icc] using h

/-- Velocity propagation uses the first-derivative range on the same closed cell. -/
def candidateVelocityCell (i : Fin 8000) : RationalInterval :=
  meanValueCellInterval (candidateVelocity i) (candidateFirstCell i)
    (referencePanelCell i) (referenceMidpointQ i)

/-- The propagated interval contains the frozen velocity on the whole closed cell. -/
private theorem candidateVelocityCell_sound (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (candidateVelocityCell i).MemReal
      (interpolatedVelocity GlobalReplay.candidateSlopes x) := by
  apply meanValueCellInterval_sound (midpoint_memReal i) (candidateVelocity_sound i)
    (contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).continuous.continuousOn
    (fun y _ ↦ (hasDerivAt_interpolatedVelocity
      GlobalReplay.candidateSlopes y).differentiableAt.hasDerivAt)
    ?_ hx
  intro y hy
  exact candidateFirstCell_sound i hi ⟨hy.1.le, hy.2.le⟩

/-- Canonical first-derivative enclosure, including the proved slope-transfer error. -/
def firstCell (i : Fin 8000) : RationalInterval :=
  (candidateFirstCell i).inflate (3 * slopeErrorQ) (by unfold slopeErrorQ; positivity)

/-- Canonical velocity enclosure, including the proved slope-transfer error. -/
def velocityCell (i : Fin 8000) : RationalInterval :=
  (candidateVelocityCell i).inflate (30 * slopeErrorQ) (by unfold slopeErrorQ; positivity)

private theorem cell_abs_le_ten (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : |x| ≤ 10 := by
  have h := Curvature.referencePanel_subset_interior i hi ((cell_mem_iff i x).mp hx)
  rw [abs_of_nonneg h.1]
  linarith [h.2]

/-- The canonical first derivative is enclosed at every point of a closed interior cell. -/
theorem firstCell_sound (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (firstCell i).MemReal (deriv (interpolatedVelocity exactSlopes) x) := by
  apply inflate_sound _ (candidateFirstCell_sound i hi hx)
  rw [(hasDerivAt_interpolatedVelocity exactSlopes x).deriv,
    (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x).deriv]
  simpa only [Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast] using
    Approximation.abs_hilbert_error_le (cell_abs_le_ten i hi hx)

/-- The canonical velocity is enclosed at every point of a closed interior cell. -/
theorem velocityCell_sound (i : Fin 8000) (hi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (velocityCell i).MemReal (interpolatedVelocity exactSlopes x) := by
  apply inflate_sound _ (candidateVelocityCell_sound i hi hx)
  have hx' := cell_abs_le_ten i hi hx
  have h := Approximation.abs_velocityError_le (x := x) (abs_le.mp hx')
  have hb := h.trans (mul_le_mul_of_nonneg_left hx'
    (mul_nonneg (by norm_num) GlobalReplay.slopeError_pos.le))
  calc
    _ ≤ 3 * GlobalReplay.slopeError * 10 := by
      simpa only [Approximation.velocityError, Pi.sub_apply] using hb
    _ = ((30 * slopeErrorQ : ℚ) : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_ofNat, slopeErrorQ_cast]
      ring

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
