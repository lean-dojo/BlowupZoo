/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryFieldWide
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound

/-!
# The data rows of the trial of (4.87) are its coefficients, at most `2¹¹⁰`

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs bounds of
integrals of the trial `w̄`, the velocity of the authors' file `up_w.mat`. The kernel programs
of this library read a stored odd field as radial and swirl rows of exact numerators with a
bound (`FieldRows`). Do the rows `auxiliaryRad`, `auxiliarySw` give this proposition for
`November.rawAuxiliary`, and with which bound?

## The idea

One kernel check compares every stored word of the radial and of the swirl array with its
slot: the word is a finite number on the grid `2⁻ᴰ`, and the slot is its numerator
(`fieldWordsCheck`). A second check reads every signed slot and compares it with a bound `d`
(`rowsBoundCheck`). A field file that is read as a stored odd field takes its radial and swirl
coefficients from these words, so the two checks give `FieldRows`, for every field file
(`FieldRows.of_fieldWordsCheck`). The rows of the trial pass both on the grid `2⁻¹¹¹`, in slots
of 186 bits, with `d = 2¹¹⁰`: this is the layout of the 25 odd inverse fields, so the programs
of that layout read the trial as a family of one field (`AuxiliaryGradientPrograms.lean`).

## Main results

All for one example, the trial of the November data.

* `auxiliaryRowsBound_check`: the rows of the trial pass `rowsBoundCheck` with `d = 2¹¹⁰`.
* `auxiliaryFieldRows`:
  `FieldRows November.rawAuxiliary 111 186 (2^110) auxiliaryRad auxiliarySw`.

## Relations

`auxiliaryRad`, `auxiliarySw` are the rows of `AuxiliaryWideRows.lean`, and
`auxiliaryFieldWords_check` is the check of `AuxiliaryFieldWide.lean`.
`rowsBoundCheck` and `FieldRows.of_fieldWordsCheck` are of `Bounds.lean`, `FieldRows` of
`Exact/OddFields/StageValues.lean`, and `November.rawAuxiliary` of
`Exact/Candidates/AuxiliaryBound.lean`, where it is by definition the file read with the shape
300 by 150. The twins are `fieldRows` (`Bounds.lean`, the 25 odd inverse fields) and
`eigenFieldRows` (`EigenFields.lean`, the eigenfunction), from the same general statement.

## What stays open

The gradient rows of the trial are read by `AuxiliaryGradientPrograms.lean`, and
`AuxiliaryGradientFinal.lean` bounds `∫ ∑ₖ |∂ₖ w̄|²` from them. Its mass rows are read by
`AuxiliaryMassPrograms.lean`, and `AuxiliaryMassFinal.lean` bounds the pairing with the
eigenfunction; the two give `‖∇w⊥‖² ≤ 89.4`. The pairings of the forcing fields with the
eigenfunction are enclosed by the node family of the block of the eigenfunction
(`November.sourceCoefficient_enclosure`, `../OddCentres/Bound.lean`). The two other families of
(4.87), the residual of the solve of the trial and the pairings of the 25 residual columns with
the eigenfunction (`OddMatrix.AuxiliaryEnclosures`, `../OddMatrix/Enclosures.lean`), are proved
in `../AuxSolve/SolveResidual.lean` and `../OddPairing/PairingChecks.lean`, and (4.87) in
`../OddMatrix/OddFamilyBounds.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- **The numerators of the trial are at most `2¹¹⁰`**: the kernel check `rowsBoundCheck` of
the 300 radial and the 300 swirl rows of 150 slots of 186 bits. A coefficient of the trial is
then at most `1/2` in absolute value. -/
theorem auxiliaryRowsBound_check :
    rowsBoundCheck 186 300 (2 ^ 110) auxiliaryRad auxiliarySw = true := by
  cega [fast]

/-- **The rows of the trial are its coefficients**, with the bound `2¹¹⁰` of the numerators:
`FieldRows` for `November.rawAuxiliary` on the grid `2⁻¹¹¹` in slots of 186 bits, from the
kernel checks `auxiliaryFieldWords_check` and `auxiliaryRowsBound_check`
(`FieldRows.of_fieldWordsCheck`); a row is cut out of its chunk, so it has 150 slots
(`slot_lt`). -/
theorem auxiliaryFieldRows :
    FieldRows November.rawAuxiliary 111 186 (2 ^ 110) auxiliaryRad auxiliarySw :=
  FieldRows.of_fieldWordsCheck auxiliaryFieldWords_check auxiliaryRowsBound_check
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

end NavierStokes.Nonuniqueness.Exact.OddFields
