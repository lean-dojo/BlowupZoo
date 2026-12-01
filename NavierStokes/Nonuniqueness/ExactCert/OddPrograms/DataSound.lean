/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageExact
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFields
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataBound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataCheck
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataBound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataCheck

/-!
# The data rows of the row program are the coefficients of the November fields

## Motivation

The first stages of the row program of the residual of a stored odd field read the radial, the
swirl and the pressure rows of the field as integers. The soundness of the stages takes two
records about these rows: `OddFields.FieldRows` for the velocity and `PressureRows` for the
pressure. Do the rows of the 25 odd inverse fields, of the eigenfunction and of the trial of
(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) have them?

## The idea

Each record has three parts: a coefficient is its signed slot over the grid, a row has 150
slots, and the numerators have a bound. The first is the kernel check of the stored words, the
third the kernel check of the sizes, and the second holds because a row is cut out of a chunk
as one slot of `224 · 150` bits.

## Main results

All for the November data (scope: one example each, the 25 fields as a family).

* `pressureRows_of_checks` (all field files, all grids, widths and bounds): `PressureRows` of
  a file read as a stored odd field, from the two kernel checks of its pressure rows.
* `fieldRows`, `pressureRows`: the 25 odd inverse fields, on the grid `2^-111`, with numerators
  at most `2^110` (velocity) and `2^113` (pressure).
* `eigenFieldRows`, `eigenPressureRows`: the eigenfunction, on the grid `2^-127`, with
  numerators at most `2^119`.
* `auxiliaryFieldRows`, `auxiliaryPressureRows`: the trial, on the grid `2^-111`, with
  numerators at most `2^110` and `2^109`.

## Relations

`OddFields.FieldRows`, `FieldRows.of_fieldWordsCheck`, `rowsBoundCheck`,
`natAbs_signedSlot_le_of_rowsBoundCheck` (`Exact/OddFields/StageValues.lean`,
`ExactCert/OddFields/Bounds.lean`); `PressureRows` (`Exact/OddPrograms/StageExact.lean`);
`Data.Field.oddCandidateOf_pressure_of_wordsCheck` (`DataPrograms.lean`); the checks of
`DataChecks.lean`, `EigenDataCheck.lean`, `EigenDataBound.lean`, `AuxiliaryDataCheck.lean`,
`AuxiliaryDataBound.lean`; `November.rawEigenfunction_eq_oddCandidateOf`
(`ExactCert/OddFields/EigenFields.lean`). The same fields have `FieldRows` in slots of 186 and
202 bits, without the pressure, in `ExactCert/OddFields/` (`OddFields.fieldRows`,
`eigenFieldRows`, `auxiliaryFieldRows`); the row program needs 224 bits for its polar stage of
the second derivative.

## What stays open

Nothing here: these are the records of the data. No stage is formed in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.Exact.OddFields

/-- **The pressure rows of a field file are its pressure coefficients, with a bound:
`PressureRows` from two kernel checks.** Let `F` be a field file, and let the rows `pr`, each
of 150 slots of width `w`, pass `pressureWordsCheck` on the grid `2⁻ᴰ` for `M` radial and 150
angular modes and `rowsBoundCheck` with the bound `d`. Then the stored odd field
`F.oddCandidateOf M 150` has `PressureRows` with these numbers. -/
theorem pressureRows_of_checks {F : Data.Field} {M D w d : ℕ} {pr : ℕ → ℕ}
    (hw : pressureWordsCheck w D M 150 F pr = true)
    (hb : rowsBoundCheck w M d pr pr = true) (hpr : ∀ m < M, pr m < 2 ^ (w * 150)) :
    PressureRows (F.oddCandidateOf M 150) D w d pr where
  pr_eq := Data.Field.oddCandidateOf_pressure_of_wordsCheck hw
  pr_lt := hpr
  pr_le := fun _ hm _ hl ↦ (natAbs_signedSlot_le_of_rowsBoundCheck hb hm hl).1

/-- **The radial and swirl rows of the odd inverse fields are their coefficients**, with the
bound `2¹¹⁰` of the numerators: `FieldRows` for `November.rawInverseOdd j` on the grid `2⁻¹¹¹`
in slots of 224 bits, from the kernel checks `velocityWords_check` and `velocityBound_check`;
a row is cut out of its chunk, so it has 150 slots (`slot_lt`). -/
theorem fieldRows (j : Fin 25) :
    FieldRows (November.rawInverseOdd j) 111 224 (2 ^ 110) (rad j) (sw j) :=
  FieldRows.of_fieldWordsCheck (velocityWords_check j j.isLt) (velocityBound_check j j.isLt)
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

/-- **The pressure rows of the odd inverse fields are their pressure coefficients**, with the
bound `2¹¹³` of the numerators: `PressureRows` for `November.rawInverseOdd j` on the grid
`2⁻¹¹¹` in slots of 224 bits. -/
theorem pressureRows (j : Fin 25) :
    PressureRows (November.rawInverseOdd j) 111 224 (2 ^ 113) (pr j) :=
  pressureRows_of_checks (pressureWords_check j j.isLt) (pressureBound_check j j.isLt)
    fun _ _ ↦ slot_lt _ _ _

/-- **The radial and swirl rows of the eigenfunction are its coefficients**, with the bound
`2¹¹⁹` of the numerators: `FieldRows` for `November.rawEigenfunction` on the grid `2⁻¹²⁷` in
slots of 224 bits, for the file read with the shape 300 by 150. -/
theorem eigenFieldRows :
    FieldRows November.rawEigenfunction 127 224 (2 ^ 119) eigenRad eigenSw := by
  rw [November.rawEigenfunction_eq_oddCandidateOf]
  exact FieldRows.of_fieldWordsCheck eigenVelocityWords_check eigenVelocityBound_check
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

/-- **The pressure rows of the eigenfunction are its pressure coefficients**, with the bound
`2¹¹⁹` of the numerators: `PressureRows` for `November.rawEigenfunction` on the grid `2⁻¹²⁷`
in slots of 224 bits. -/
theorem eigenPressureRows :
    PressureRows November.rawEigenfunction 127 224 (2 ^ 119) eigenPr := by
  rw [November.rawEigenfunction_eq_oddCandidateOf]
  exact pressureRows_of_checks eigenPressureWords_check eigenPressureBound_check
    fun _ _ ↦ slot_lt _ _ _

/-- **The radial and swirl rows of the trial are its coefficients**, with the bound `2¹¹⁰` of
the numerators: `FieldRows` for `November.rawAuxiliary` on the grid `2⁻¹¹¹` in slots of 224
bits. -/
theorem auxiliaryFieldRows :
    FieldRows November.rawAuxiliary 111 224 (2 ^ 110) auxiliaryRad auxiliarySw :=
  FieldRows.of_fieldWordsCheck auxiliaryVelocityWords_check auxiliaryVelocityBound_check
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

/-- **The pressure rows of the trial are its pressure coefficients**, with the bound `2¹⁰⁹`
of the numerators: `PressureRows` for `November.rawAuxiliary` on the grid `2⁻¹¹¹` in slots of
224 bits. -/
theorem auxiliaryPressureRows :
    PressureRows November.rawAuxiliary 111 224 (2 ^ 109) auxiliaryPr :=
  pressureRows_of_checks auxiliaryPressureWords_check auxiliaryPressureBound_check
    fun _ _ ↦ slot_lt _ _ _

end NavierStokes.Nonuniqueness.Exact.OddPrograms
