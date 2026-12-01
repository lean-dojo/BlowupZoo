/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.CoarseBounds
public import DeGregorio.Certificates.Residual.Canonical.Transfer
public import CAS.CEGA
public meta import DeGregorio.Certificates.Residual.Canonical.CoarseBounds
public meta import DeGregorio.Certificates.Residual.Canonical.Transfer

/-!
# A uniform error bound for the canonical residual

Expand the residual difference before enclosing its factors. Each term then
contains a certified spline error. The coarse candidate bounds leave ample
room to enclose the total error by `10⁻¹²` on every panel, including its
endpoints. This is a continuum estimate, independent of the midpoint samples.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

private def supportInterval : RationalInterval := ⟨⟨0, 10⟩, by decide⟩

private def uniformResidualTransfer : RationalInterval :=
  residualDifferenceInterval
    (symmetricErrorInterval 201 (by norm_num))
    (symmetricErrorInterval 2010 (by norm_num))
    (symmetricErrorInterval 11 (by norm_num))
    (symmetricErrorInterval 2 (by norm_num))
    reactionErrorInterval (transportCellErrorInterval supportInterval)
    profileValueErrorInterval profileFirstErrorInterval

private theorem uniformResidualTransfer_bounds :
    (-1 / 10 ^ 12 : ℚ) ≤ uniformResidualTransfer.lo ∧
      uniformResidualTransfer.hi ≤ (1 / 10 ^ 12 : ℚ) := by
  cega [fast]

/-- The exact-slope and candidate residuals differ by at most `10⁻¹²`
throughout every closed panel. -/
private theorem abs_canonicalPanelResidual_sub_candidate_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |canonicalPanelResidual i x - candidatePanelResidual i x| ≤ 1 / 10 ^ 12 := by
  have hs := mem_support_of_mem_referencePanel i hx
  have hc := abs_candidateNormalization_le
  have hu := abs_candidate_velocity_le hs
  have hd := abs_candidate_velocity_deriv_le hs
  have hm : uniformResidualTransfer.MemReal
      (canonicalPanelResidual i x - candidatePanelResidual i x) := by
    apply canonicalPanelResidualDifference_mem i (X := supportInterval)
    · simpa only [supportInterval, MemReal, Rat.cast_zero, Rat.cast_ofNat, mem_Icc] using hs
    · exact hx
    · apply symmetricErrorInterval_sound
      norm_num only [Rat.cast_ofNat]
      exact (abs_add_le _ _).trans ((add_le_add hc hd).trans (by norm_num))
    · apply symmetricErrorInterval_sound
      norm_num only [Rat.cast_ofNat]
      have hcx : |candidateNormalization * x| ≤ 10 := by
        rw [abs_mul]
        exact (mul_le_mul hc (by simpa only [abs_of_nonneg hs.1] using hs.2)
          (abs_nonneg x) (by norm_num)).trans (by norm_num)
      exact (abs_add_le _ _).trans ((add_le_add hcx hu).trans (by norm_num))
    · apply symmetricErrorInterval_sound
      norm_num only [Rat.cast_ofNat]
      exact abs_candidate_panel_le i hx
    · apply symmetricErrorInterval_sound
      norm_num only [Rat.cast_ofNat]
      exact (Convolution.abs_candidate_first_jet_le i hx).trans (by norm_num)
  have h := mem_Icc_of_bounds hm uniformResidualTransfer_bounds.1
    uniformResidualTransfer_bounds.2
  rw [abs_le]
  simpa only [mem_Icc, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat, neg_div] using h

/-- On an open panel the uniform transfer bound applies to the canonical residual. -/
theorem abs_canonicalResidual_sub_candidate_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |canonicalResidual x - candidatePanelResidual i x| ≤ 1 / 10 ^ 12 := by
  rw [canonicalResidual_eq_panel i hx]
  exact abs_canonicalPanelResidual_sub_candidate_le i ⟨hx.1.le, hx.2.le⟩

end DeGregorio.Certificates.Residual
