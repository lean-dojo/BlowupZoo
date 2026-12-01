/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFieldWide
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds

/-!
# The data rows of the November eigenfunction are its coefficients, at most `2¹¹⁹`

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a bound of
`d₀ = ‖∇v̄‖²` for the normalized eigenfunction `v̄ = v_raw / ‖v_raw‖`. The kernel programs of
the gradient rows (`Exact/OddFields/GradientPrograms.lean`) read a stored odd field as radial
and swirl rows of exact numerators with a bound (`FieldRows`). Do the rows `eigenRad`,
`eigenSw` give this for the raw eigenfunction `November.rawEigenfunction`, and with which
bound?

## The idea

A kernel check has passed: every radial and swirl word of `up_eig.mat` is a finite number on
the grid `2⁻¹²⁷`, and the stored slot is its numerator (`eigenFieldWords_check`). The raw
eigenfunction reads its radial and swirl coefficients as the values of these words. So each
coefficient is its slot over `2¹²⁷`, with no rounding. A second kernel check reads every signed
slot of the stored rows and compares it with `2¹¹⁹`: 300 rows of 150 slots for each of the two
arrays. A coefficient is then at most `2⁻⁸` in absolute value. The two facts are the
proposition `FieldRows` that the general statements about the first stage ask for. The bound
for one stored odd field (`integral_sum_inner_fderiv_le_storedGram`, `GradientFinal.lean`)
takes it as it is.

## Main results

All for one example, the eigenfunction of the November data.

* `November.rawEigenfunction_eq_oddCandidateOf`: the raw eigenfunction is the file of the
  eigenpair read with the shape 300 by 150.
* `rawEigenfunction_radial`, `rawEigenfunction_swirl`: for `m < 300`, `l < 150` the
  coefficients of `November.rawEigenfunction` are the signed slots `l` of `eigenRad m` and
  `eigenSw m` over `2^127`.
* `eigenRowsBound_check`: the rows pass `rowsBoundCheck` with `d = 2¹¹⁹`.
* `eigenFieldRows`: `FieldRows November.rawEigenfunction 127 202 (2^119) eigenRad eigenSw`.

## Relations

`eigenRad`, `eigenSw` are the rows of `EigenWideRows.lean` and `eigenFieldWords_check` is the
check of `EigenFieldWide.lean`. `Data.Field.oddCandidateOf_radial_of_wordsCheck` and
`oddCandidateOf_swirl_of_wordsCheck` are of `Fields.lean`, `rowsBoundCheck` and
`natAbs_signedSlot_le_of_rowsBoundCheck` of `Bounds.lean`, `FieldRows` of
`Exact/OddFields/StageValues.lean`, `Data.Field.oddCandidateOf_shape` of
`Exact/Candidates/Inverse.lean`. The twin for the 25 odd inverse fields is `fieldRows`
(`Bounds.lean`), on the grid `2⁻¹¹¹` in slots of 186 bits with the bound `2¹¹⁰`.
`eigenFieldRows` is the hypothesis `hB` of `abs_sub_gradientStage_slot_le_gradientMode`
(`Exact/OddFields/GradientModeRows.lean`); the slots of 202 bits are rounded by `2⁷⁵` there.
The scale of the field is `November.rawEigenfunction_scale`
(`Exact/Candidates/Normalization.lean`). `EigenGradientPrograms.lean` runs the programs of the
gradient rows on these rows, and `CrossPrograms.lean` the programs of the mass rows, with the
eigenfunction as a 26th field. `EigenGradientFinal.lean` and `CoefficientSums.lean` use
`eigenFieldRows`.

## What stays open

No bound of `d₀` is proved here: `d₀ ≤ 2` is `OddMatrix.gradVbarSq_le_two`
(`ExactCert/OddMatrix/GradientTest.lean`), from the gradient rows (`EigenGradientFinal.lean`)
and the mass (`CrossFinal.lean`). The bound `2¹¹⁹` is one number for all coefficients; no
weighted sum of the coefficients is stated. The polar overwrite is not needed as rows, and the
pressure array is not stated. `November.rawEigenfunction_eq_oddCandidateOf` belongs next to
`Data.Field.oddCandidateOf_shape` in `Exact/Candidates/Inverse.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

/-- **The raw eigenfunction is its file read with the shape 300 by 150.** The file of the
eigenpair has 300 radial and 150 angular modes by definition, so this is
`Data.Field.oddCandidateOf_shape` for it. The statements about a file read with a given shape
(`Data.Field.oddCandidateOf_radial_of_wordsCheck`) then apply to `November.rawEigenfunction`. -/
theorem November.rawEigenfunction_eq_oddCandidateOf :
    November.rawEigenfunction = Data.Eigenpair.field.oddCandidateOf 300 150 :=
  (Data.Field.oddCandidateOf_shape Data.Eigenpair.field).symm

end NavierStokes.Nonuniqueness.Exact

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-! ### The coefficients -/

/-- **The radial coefficients of the eigenfunction are its stored numerators.** For `m < 300`,
`l < 150`, the radial coefficient `(m, l)` of `November.rawEigenfunction` is the signed slot `l`
of `eigenRad m` over `2^127`, with no rounding: the kernel check `eigenFieldWords_check` with
`Data.Field.oddCandidateOf_radial_of_wordsCheck`. -/
theorem rawEigenfunction_radial (m : Fin 300) (l : Fin 150) :
    November.rawEigenfunction.radial m l = (signedSlot 202 l (eigenRad m) : ℝ) / 2 ^ 127 := by
  rw [November.rawEigenfunction_eq_oddCandidateOf]
  exact Data.Field.oddCandidateOf_radial_of_wordsCheck eigenFieldWords_check m l

/-- **The swirl coefficients of the eigenfunction are its stored numerators.** For `m < 300`,
`l < 150`, the swirl coefficient `(m, l)` of `November.rawEigenfunction` is the signed slot `l`
of `eigenSw m` over `2^127`, with no rounding: the kernel check `eigenFieldWords_check` with
`Data.Field.oddCandidateOf_swirl_of_wordsCheck`. -/
theorem rawEigenfunction_swirl (m : Fin 300) (l : Fin 150) :
    November.rawEigenfunction.swirl m l = (signedSlot 202 l (eigenSw m) : ℝ) / 2 ^ 127 := by
  rw [November.rawEigenfunction_eq_oddCandidateOf]
  exact Data.Field.oddCandidateOf_swirl_of_wordsCheck eigenFieldWords_check m l

/-! ### The bound of the numerators -/

set_option maxRecDepth 100000 in
-- the kernel reads the 90,000 slots of the two arrays
/-- **The numerators of the eigenfunction are at most `2¹¹⁹`**: the kernel check
`rowsBoundCheck` of the 300 radial and the 300 swirl rows of 150 slots of 202 bits. -/
theorem eigenRowsBound_check : rowsBoundCheck 202 300 (2 ^ 119) eigenRad eigenSw = true := by
  cega

/-! ### The rows as the data of the programs -/

/-- **The rows of the eigenfunction are its coefficients**, with the bound `2¹¹⁹` of the
numerators: `FieldRows` for `November.rawEigenfunction` on the grid `2⁻¹²⁷` in slots of 202
bits, from the kernel checks `eigenFieldWords_check` and `eigenRowsBound_check`
(`FieldRows.of_fieldWordsCheck`, `Bounds.lean`), for the file read with the shape 300 by 150
(`November.rawEigenfunction_eq_oddCandidateOf`); a row is cut out of its chunk, so it has 150
slots (`slot_lt`). -/
theorem eigenFieldRows :
    FieldRows November.rawEigenfunction 127 202 (2 ^ 119) eigenRad eigenSw := by
  rw [November.rawEigenfunction_eq_oddCandidateOf]
  exact FieldRows.of_fieldWordsCheck eigenFieldWords_check eigenRowsBound_check
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

end NavierStokes.Nonuniqueness.Exact.OddFields
