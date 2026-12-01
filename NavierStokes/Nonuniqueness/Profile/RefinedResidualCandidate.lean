/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedRadialResidualRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedRadialResidualRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedRadialResidualRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedSwirlResidualRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedSwirlResidualRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedSwirlResidualRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPressureResidualRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPressureResidualRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPressureResidualRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPolarResidualRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPolarResidualRows1

/-!
# The refined candidate's data rows for the residual certificate

The checked rows give what the residual certificate needs of the refined candidate: the radial,
swirl and pressure coefficients are within `2 ^ -120` of packed rows with entries at most
`2 ^ 125`, and the stored polar rows pass the stencil check against the radial rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig

/-- All 1200 refined radial rows pass the scale-`2^120` word-truncation check and the signed
coefficient guard. -/
theorem refinedRadialRows_check :
    ∀ m : Fin 1200, dataRowCheck (refinedRadialRow m) (refinedRadialWordRows.getNat m) = true :=
  forall_of_rangeAll (rangeAll_append (rangeAll_append refinedRadialRows_range0
    refinedRadialRows_range1) refinedRadialRows_range2)

/-- The refined radial rows are packed rows of the residual program. -/
theorem packedRows_refinedRadialRow : PackedRows 1200 refinedRadialRow :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refinedRadialRows_check ⟨m, hm⟩
    simp only [dataRowCheck, Bool.and_eq_true] at h
    exact h.2

/-- The refined radial coefficients are within `2 ^ -120` of the rows. -/
theorem abs_refinedRadial_sub_rowArray_le (m : Fin 1200) (l : Fin 150) :
    |((publishedCoefficient refinedRadialWords m l : ℚ) : ℝ) -
        ((rowArray 1200 refinedRadialRow m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_publishedCoefficient_sub_rowArray_le refinedRadialWords_get refinedRadialRows_check m l

/-- All 1200 refined swirl rows pass the scale-`2^120` word-truncation check and the signed
coefficient guard. -/
theorem refinedSwirlRows_check :
    ∀ m : Fin 1200, dataRowCheck (refinedSwirlRow m) (refinedSwirlWordRows.getNat m) = true :=
  forall_of_rangeAll (rangeAll_append (rangeAll_append refinedSwirlRows_range0
    refinedSwirlRows_range1) refinedSwirlRows_range2)

/-- The refined swirl rows are packed rows of the residual program. -/
theorem packedRows_refinedSwirlRow : PackedRows 1200 refinedSwirlRow :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refinedSwirlRows_check ⟨m, hm⟩
    simp only [dataRowCheck, Bool.and_eq_true] at h
    exact h.2

/-- The refined swirl coefficients are within `2 ^ -120` of the rows. -/
theorem abs_refinedSwirl_sub_rowArray_le (m : Fin 1200) (l : Fin 150) :
    |((publishedCoefficient refinedSwirlWords m l : ℚ) : ℝ) -
        ((rowArray 1200 refinedSwirlRow m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_publishedCoefficient_sub_rowArray_le refinedSwirlWords_get refinedSwirlRows_check m l

/-- All 1200 refined pressure rows pass the scale-`2^120` word-truncation check and the signed
coefficient guard. -/
theorem refinedPressureRows_check :
    ∀ m : Fin 1200, dataRowCheck (refinedPressureRow m) (refinedPressureWordRows.getNat m) = true :=
  forall_of_rangeAll (rangeAll_append (rangeAll_append refinedPressureRows_range0
    refinedPressureRows_range1) refinedPressureRows_range2)

/-- The refined pressure rows are packed rows of the residual program. -/
theorem packedRows_refinedPressureRow : PackedRows 1200 refinedPressureRow :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refinedPressureRows_check ⟨m, hm⟩
    simp only [dataRowCheck, Bool.and_eq_true] at h
    exact h.2

/-- The refined pressure coefficients are within `2 ^ -120` of the rows. -/
theorem abs_refinedPressure_sub_rowArray_le (m : Fin 1200) (l : Fin 150) :
    |((publishedCoefficient refinedPressureWords m l : ℚ) : ℝ) -
        ((rowArray 1200 refinedPressureRow m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_publishedCoefficient_sub_rowArray_le refinedPressureWords_get refinedPressureRows_check m l

/-- All 1201 refined polar rows pass both the rounded radial-overwrite stencil check and the signed
coefficient guard. -/
theorem refinedPolarRows_check : ∀ m : Fin (1200 + 1),
    (polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m &&
      guardRowCheck (refinedPolarRow m)) = true :=
  forall_of_rangeAll (show RangeAll _ 0 (600 + 601) from
    rangeAll_append refinedPolarRows_range0 refinedPolarRows_range1)

/-- The refined polar rows pass the stencil check against the radial rows. -/
theorem refinedPolarRows_stencil (m : Fin (1200 + 1)) :
    polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m = true := by
  have h := refinedPolarRows_check m
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- The refined polar rows are packed rows of the residual program. -/
theorem packedRows_refinedPolarRow : PackedRows (1200 + 1) refinedPolarRow :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refinedPolarRows_check ⟨m, hm⟩
    simp only [Bool.and_eq_true] at h
    exact h.2

end NavierStokes.SpectralProfile
