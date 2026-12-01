/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BandMass
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ColumnSizeSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataMassesChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataSeriesMasses
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataSeriesMasses
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The frequency budgets of the leaves of the November odd fields, from their stored masses

## Motivation

The radial rule of the ball family of (4.78) and of the pairings of (4.87) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) needs, for the residual table of each of the 25 stored odd
inverse fields, of the eigenfunction and of the trial, how much the coefficients in `β` of
its rows add up to in each band of the frequency. The budgets of the leaves of a field are
proved for every stored odd field whose masses pass their kernel checks. Do the November
fields pass, and which band lists do their leaves have?

## The idea

They pass. For each field the kernel has checked twelve tables of the masses of its data rows
against the stored sizes of the angular rows, and the masses of 24 series in eleven bands of
width `64` against sums over these tables (`DataMasses‹j›.lean`, `DataSeriesMasses‹j›.lean`
and their twins). The stored sizes bound the exact angular rows (`ColumnSizeSound.lean`). So
the masses read from the tables are row masses of the field, and every leaf of the field has
the band list `leafCaps` of the stored masses of its series: natural numbers over
`8 · 2^(D + 80)`, where `2^-D` is the grid of the field.

## Main results

For the November data (one example each field; `Λ` is any rational bound of `|λ|`, `A` any
profile).

* `rowMasses_massTables`, `rowMasses_eigenMassTables`, `rowMasses_auxiliaryMassTables`: the
  stored tables are row masses of the 25 inverse fields, of the eigenfunction and of the
  trial.
* `hasRowBudget_bandPoly_residualLeaves_rawInverseOdd`,
  `hasRowBudget_bandPoly_residualLeaves_rawEigenfunction`,
  `hasRowBudget_bandPoly_residualLeaves_rawAuxiliary`: the leaves `i ≤ 12` and `24 ≤ i ≤ 26`
  of the residual of the field have the band lists `leafCaps 11 191 Λ (seriesMasses j) i`,
  `leafCaps 11 207 Λ eigenSeriesMasses i`, `leafCaps 11 191 Λ auxiliarySeriesMasses i` at the
  band width `64`.

## Relations

`hasRowBudget_bandPoly_residualLeaves_of_check`, `rowMasses_tableMass`,
`massTableCheck_of_mem_massPairs`, `leafCaps` (`Exact/OddPrograms/BandMass.lean`);
`sum_abs_familyLaurent_le_oddColumnSize` (`ColumnSizeSound.lean`); `fieldRows`,
`pressureRows`, `eigenFieldRows`, `eigenPressureRows`, `auxiliaryFieldRows`,
`auxiliaryPressureRows` (`DataSound.lean`); the kernel checks `massTables_radial`,
`massTables_swirl`, `massTables_pressure`, `seriesMasses_check` (`DataMassesChecks.lean`) and
their twins for the eigenfunction and the trial. The leaves `13` to `22` of the profile and
the tables at every `θ` are in `TableBudgetRows.lean`.

## What stays open

The band lists bound sums of absolute values: they do not see the cancellation between the
terms of a leaf. The bounds of the derivatives of the radial functions and the rule over the
ball are not in this folder.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile

/-! ### The stored tables are row masses -/

/-- The stored tables of the polar source of the inverse field `j < 25` are those of its
radial source, which reads the same rows. -/
theorem massTables_one {j : ℕ} (hj : j < 25) (f : ℕ) : massTables j 1 f = massTables j 0 f := by
  interval_cases j <;> rfl

/-- **The stored tables of the inverse field `j` are row masses** for the stored sizes of the
angular rows over `2^80` and the pairs of `massPairs`: the kernel checks of its twelve
tables. -/
theorem rowMasses_massTables {j : ℕ} (hj : j < 25) :
    RowMasses 224 300 (rad j) (sw j) (pr j) (fun f l ↦ (oddColumnSize f l : ℝ) / 2 ^ 80) 80
      (fun c f ↦ (c, f) ∈ massPairs) (tableMass 256 (massTables j)) :=
  rowMasses_tableMass 80 (massTableCheck_of_mem_massPairs (massTables_radial j hj)
    (massTables_one hj) (massTables_swirl j hj) (massTables_pressure j hj))

/-- **The stored tables of the eigenfunction are row masses** for the stored sizes of the
angular rows over `2^80` and the pairs of `massPairs`. -/
theorem rowMasses_eigenMassTables :
    RowMasses 224 300 eigenRad eigenSw eigenPr (fun f l ↦ (oddColumnSize f l : ℝ) / 2 ^ 80) 80
      (fun c f ↦ (c, f) ∈ massPairs) (tableMass 256 eigenMassTables) :=
  rowMasses_tableMass 80 (massTableCheck_of_mem_massPairs eigenMassTables_radial
    (fun _ ↦ rfl) eigenMassTables_swirl eigenMassTables_pressure)

/-- **The stored tables of the trial are row masses** for the stored sizes of the angular rows
over `2^80` and the pairs of `massPairs`. -/
theorem rowMasses_auxiliaryMassTables :
    RowMasses 224 300 auxiliaryRad auxiliarySw auxiliaryPr
      (fun f l ↦ (oddColumnSize f l : ℝ) / 2 ^ 80) 80 (fun c f ↦ (c, f) ∈ massPairs)
      (tableMass 256 auxiliaryMassTables) :=
  rowMasses_tableMass 80 (massTableCheck_of_mem_massPairs auxiliaryMassTables_radial
    (fun _ ↦ rfl) auxiliaryMassTables_swirl auxiliaryMassTables_pressure)

/-! ### The leaves of the three families -/

variable {N K : ℕ}

/-- The exponents of a field with 300 radial modes, at most `606`, have bands below `11` at
the band width `64`. -/
theorem bandIndex_field_lt : bandIndex 64 (2 * 300 + 6) < 11 := by decide

/-- **The leaves of the residual of the inverse field `j`, in bands of width `64`.** For every
profile `A`, every `λ` with `|λ| ≤ Λ` and every leaf `i ≤ 12` or `24 ≤ i ≤ 26`: the 601
entries of the leaf, as functions of `β`, have the budget of the band list
`leafCaps 11 191 Λ (seriesMasses j) i` of the stored masses of the field, on the grid
`8 · 2^191`. -/
theorem hasRowBudget_bandPoly_residualLeaves_rawInverseOdd (j : Fin 25)
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) {i : ℕ}
    (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    HasRowBudget 601 (fun β ↦ residualLeaves (November.rawInverseOdd j) A lam β i)
      (bandPoly 64 (leafCaps 11 191 Λ (seriesMasses j) i)) :=
  hasRowBudget_bandPoly_residualLeaves_of_check (November.rawInverseOdd_scale j) (fieldRows j)
    (pressureRows j) (rowMasses_massTables j.isLt) (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt (seriesMasses_check j j.isLt) A hΛ hi

/-- **The leaves of the residual of the eigenfunction, in bands of width `64`**, with the band
lists `leafCaps 11 207 Λ eigenSeriesMasses i` on the grid `8 · 2^207`; the scope of
`hasRowBudget_bandPoly_residualLeaves_rawInverseOdd`. -/
theorem hasRowBudget_bandPoly_residualLeaves_rawEigenfunction
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) {i : ℕ}
    (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    HasRowBudget 601 (fun β ↦ residualLeaves November.rawEigenfunction A lam β i)
      (bandPoly 64 (leafCaps 11 207 Λ eigenSeriesMasses i)) :=
  hasRowBudget_bandPoly_residualLeaves_of_check November.rawEigenfunction_scale eigenFieldRows
    eigenPressureRows rowMasses_eigenMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt eigenSeriesMasses_check A hΛ hi

/-- **The leaves of the residual of the trial of (4.87), in bands of width `64`**, with the
band lists `leafCaps 11 191 Λ auxiliarySeriesMasses i` on the grid `8 · 2^191`; the scope of
`hasRowBudget_bandPoly_residualLeaves_rawInverseOdd`. -/
theorem hasRowBudget_bandPoly_residualLeaves_rawAuxiliary
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) {i : ℕ}
    (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    HasRowBudget 601 (fun β ↦ residualLeaves November.rawAuxiliary A lam β i)
      (bandPoly 64 (leafCaps 11 191 Λ auxiliarySeriesMasses i)) :=
  hasRowBudget_bandPoly_residualLeaves_of_check November.rawAuxiliary_scale auxiliaryFieldRows
    auxiliaryPressureRows rowMasses_auxiliaryMassTables (fun _ _ h ↦ h)
    (fun _ hf l ↦ sum_abs_familyLaurent_le_oddColumnSize hf l) (by norm_num)
    bandIndex_field_lt auxiliarySeriesMasses_check A hΛ hi

end NavierStokes.Nonuniqueness.Exact.OddPrograms
