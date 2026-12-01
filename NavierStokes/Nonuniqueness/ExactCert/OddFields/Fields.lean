/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide00
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide01
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide02
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide03
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide04
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide05
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide06
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide07
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide08
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide09
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide10
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide11
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide12
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide13
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide14
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide15
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide16
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide17
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide18
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide19
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide20
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide21
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide22
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide23
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.FieldWide24
public import NavierStokes.Nonuniqueness.Exact.Candidates.Inverse

/-!
# The data rows of the November odd inverse fields are their coefficients

## Motivation

Do the rows `rad j`, `sw j` belong to the raw odd inverse fields `Φ_j^v` of the authors' files
(arXiv:2509.25116v3, Section 6.4, p. 64), as Lean reads them?

## The idea

For each of the 25 fields a kernel check has passed: every radial and swirl word is a finite
number on the grid `2^111`, and the stored slot is its numerator. The field
`November.rawInverseOdd j` reads its radial and swirl coefficients as the values of these
words. So each coefficient is its slot over `2^111`, with no rounding.

## Main results

* `Data.Field.oddCandidateOf_radial_of_wordsCheck`, `oddCandidateOf_swirl_of_wordsCheck` (scope:
  all field files, all sizes `M`, `L`, all grids and slot widths, all rows that pass the
  check): the radial and swirl coefficients of the file, read as a stored odd field, are the
  slots of the rows over `2^D`.
* `fieldWords_check` (one example, the 25 fields of the November data): the 25 checks.
* `rawInverseOdd_radial`, `rawInverseOdd_swirl` (one example): for `j < 25`, `m < 300`,
  `l < 150`, the coefficients of `November.rawInverseOdd j` are the signed slots `l` of
  `rad j m` and `sw j m` over `2^111`.

## Relations

`fieldWordsCheck` and `cast_binary64DyadicValue_of_gridSlotCheck` are of
`ExactCert/Interaction/WordRows.lean`; `Data.Field.oddCandidateOf` and `November.rawInverseOdd`
of `Exact/Candidates/Inverse.lean`. The twin for the even inverse fields is `Interaction.fieldRows`
(`ExactCert/Interaction/Fields.lean`), which gives level 8's `FieldRows` and has the polar rows
and a bound of the coefficient sums as well. The exact rules for the pairings of these fields
are `November.gramPhiRawOdd_eq_periodRule` (`Exact/Candidates/OddGramRule.lean`) for the
masses and `November.gramGradRawOdd_eq_periodRule` (`OddGradientRule.lean`) for the gradients;
for the masses also `November.gramPhiRawOdd_eq_nodes` (`OddGramSplit.lean`), by columns.

## What stays open

The program of the mass rows reads these rows (`MassPrograms.lean`), with the bound `2¹¹⁰` of
the numerators (`Bounds.lean`), and (4.81) follows (`../OddMatrix/MassTest.lean`). The polar
overwrite is not needed as rows. The pressure array is not stated. The two
general lemmas belong next to `fieldRows_decaying` in `ExactCert/Interaction/WordRows.lean`.
Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open CAS.Numerics

/-- **The radial coefficients of a field file, read as a stored odd field, are the numerators of
its rows.** If the rows `rad`, `sw` pass `fieldWordsCheck` on the grid `2^D` in slots of width
`w`, then for `m < M`, `l < L` the radial coefficient `(m, l)` of `F.oddCandidateOf M L` is the
signed slot `l` of `rad m` over `2^D`. -/
theorem Data.Field.oddCandidateOf_radial_of_wordsCheck {F : Data.Field} {M L D w : ℕ}
    {rad sw : ℕ → ℕ} (h : fieldWordsCheck w D M L F rad sw = true) (m : Fin M) (l : Fin L) :
    (F.oddCandidateOf M L).radial m l = (signedSlot w l (rad m) : ℝ) / 2 ^ D := by
  have hml := natAll_spec (natAll_spec h m.isLt) l.isLt
  simp only [Bool.and_eq_true] at hml
  exact cast_binary64DyadicValue_of_gridSlotCheck hml.1

/-- **The swirl coefficients of a field file, read as a stored odd field, are the numerators of
its rows**: as `oddCandidateOf_radial_of_wordsCheck`, for the swirl array and the rows `sw`. -/
theorem Data.Field.oddCandidateOf_swirl_of_wordsCheck {F : Data.Field} {M L D w : ℕ}
    {rad sw : ℕ → ℕ} (h : fieldWordsCheck w D M L F rad sw = true) (m : Fin M) (l : Fin L) :
    (F.oddCandidateOf M L).swirl m l = (signedSlot w l (sw m) : ℝ) / 2 ^ D := by
  have hml := natAll_spec (natAll_spec h m.isLt) l.isLt
  simp only [Bool.and_eq_true] at hml
  exact cast_binary64DyadicValue_of_gridSlotCheck hml.2

end NavierStokes.Nonuniqueness.Exact

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- For each of the 25 odd inverse fields the radial and swirl rows hold the exact numerators
on the grid `2^111` of the stored words: the 25 kernel checks. -/
theorem fieldWords_check : ∀ j < 25,
    fieldWordsCheck 186 111 300 150 (Data.InverseOdd.field j) (rad j) (sw j) = true := by
  intro j hj
  interval_cases j
  exacts [fieldWords_check00, fieldWords_check01, fieldWords_check02, fieldWords_check03,
    fieldWords_check04, fieldWords_check05, fieldWords_check06, fieldWords_check07,
    fieldWords_check08, fieldWords_check09, fieldWords_check10, fieldWords_check11,
    fieldWords_check12, fieldWords_check13, fieldWords_check14, fieldWords_check15,
    fieldWords_check16, fieldWords_check17, fieldWords_check18, fieldWords_check19,
    fieldWords_check20, fieldWords_check21, fieldWords_check22, fieldWords_check23,
    fieldWords_check24]

/-- **The radial coefficients of the odd inverse fields are their stored numerators.** For
`j < 25`, `m < 300`, `l < 150`, the radial coefficient `(m, l)` of `November.rawInverseOdd j` is
the signed slot `l` of `rad j m` over `2^111`, with no rounding. -/
theorem rawInverseOdd_radial (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    (November.rawInverseOdd j).radial m l = (signedSlot 186 l (rad j m) : ℝ) / 2 ^ 111 :=
  Data.Field.oddCandidateOf_radial_of_wordsCheck (fieldWords_check j j.isLt) m l

/-- **The swirl coefficients of the odd inverse fields are their stored numerators.** For
`j < 25`, `m < 300`, `l < 150`, the swirl coefficient `(m, l)` of `November.rawInverseOdd j` is
the signed slot `l` of `sw j m` over `2^111`, with no rounding. -/
theorem rawInverseOdd_swirl (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    (November.rawInverseOdd j).swirl m l = (signedSlot 186 l (sw j m) : ℝ) / 2 ^ 111 :=
  Data.Field.oddCandidateOf_swirl_of_wordsCheck (fieldWords_check j j.isLt) m l

end NavierStokes.Nonuniqueness.Exact.OddFields
