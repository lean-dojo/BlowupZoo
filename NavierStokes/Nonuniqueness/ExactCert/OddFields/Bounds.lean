/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Fields
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues

/-!
# The numerators of the 25 odd inverse fields are at most `2¹¹⁰`

## Motivation

The first stage of the mass rows of the odd inverse fields (`Exact/OddFields/StagePrograms.lean`)
adds up to 600 products of a numerator of a field and a word in one slot of 186 bits. For
(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) these sums must not
leave their slots. How large are the numerators of the radial and swirl arrays of the 25 odd
inverse fields on the grid `2⁻¹¹¹`?

## The idea

The kernel reads every signed slot of every stored row and compares it with `2¹¹⁰`: 300 rows of
150 slots for each of the two arrays of each field. A coefficient is then at most `1/2` in
absolute value. With the kernel check of the words (`Fields.lean`) this is the proposition
`FieldRows` that the general statements about the first stage ask for; the step from the two
checks to `FieldRows` is stated once, for every field file.

## Main results

* `rowsBoundCheck`, `natAbs_signedSlot_le_of_rowsBoundCheck` (scope: all rows, widths and
  bounds): the check that every numerator of the radial and swirl rows is at most `d` in
  absolute value, and what it gives.
* `FieldRows.of_fieldWordsCheck` (scope: all field files, read with 150 angular modes and any
  number `M` of radial modes, all grids, slot widths and bounds, all rows of 150 slots that
  pass `fieldWordsCheck` and `rowsBoundCheck`): `FieldRows (F.oddCandidateOf M 150) D w d rad sw`.
* `rowsBound_check` (one example, the November data): the 25 odd inverse fields pass it with
  `d = 2¹¹⁰`.
* `fieldRows` (one example): `FieldRows (rawInverseOdd j) 111 186 (2^110) (rad j) (sw j)`.

## Relations

`rad`, `sw` are the rows of `WideRows.lean`; `fieldWords_check` and
`Data.Field.oddCandidateOf_radial_of_wordsCheck`, `oddCandidateOf_swirl_of_wordsCheck` are of
`Fields.lean`; `FieldRows` is of `Exact/OddFields/StageValues.lean`. The rows of the
eigenfunction (`eigenFieldRows`, `EigenFields.lean`) and of the trial of (4.87)
(`auxiliaryFieldRows`, `AuxiliaryFields.lean`) are cases of `FieldRows.of_fieldWordsCheck` too.
The statement `fieldRows` is
the hypothesis `hF` of `OddFields.abs_massNodeValue_sub_roundedPartV_le`
(`Exact/OddFields/StageSound.lean`). The twin for the even inverse fields is
`Interaction.fieldRows` (`ExactCert/Interaction/Fields.lean`), whose bound comes from level 8's
`fieldRowsCheck`.

## What stays open

Nothing for these rows. The bound is one number for all coefficients; no weighted sum of the
coefficients is stated.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The check that every signed slot `l < 150` of the rows `rad m`, `sw m`, `m < M`, of slots of
width `w` is at most `d` in absolute value: the slot lies between `slotBias w - d` and
`slotBias w + d`. Level 8's `fieldRowsCheck` tests the same rows with SymLean's `slotAbs`,
together with polar rows, which this layout does not store. -/
def rowsBoundCheck (w M d : ℕ) (rad sw : ℕ → ℕ) : Bool :=
  natAll M fun m ↦ natAll 150 fun l ↦
    (Nat.ble (Nat.sub (slotBias w) d) (slot w l (rad m)) &&
      Nat.ble (slot w l (rad m)) (Nat.add (slotBias w) d)) &&
    (Nat.ble (Nat.sub (slotBias w) d) (slot w l (sw m)) &&
      Nat.ble (slot w l (sw m)) (Nat.add (slotBias w) d))

/-- **A passing check bounds the numerators** of the radial and of the swirl rows by `d`. -/
theorem natAbs_signedSlot_le_of_rowsBoundCheck {w M d : ℕ} {rad sw : ℕ → ℕ}
    (h : rowsBoundCheck w M d rad sw = true) {m l : ℕ} (hm : m < M) (hl : l < 150) :
    (signedSlot w l (rad m)).natAbs ≤ d ∧ (signedSlot w l (sw m)).natAbs ≤ d := by
  have hml := natAll_spec (natAll_spec h hm) hl
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.add_eq] at hml
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hml
  unfold signedSlot
  constructor <;> omega

/-- **The rows of a field file are its coefficients, with a bound: `FieldRows` from two kernel
checks.** Let `F` be a field file, and let the rows `rad`, `sw`, each of 150 slots of width
`w`, pass `fieldWordsCheck` on the grid `2⁻ᴰ` for `M` radial and 150 angular modes, and
`rowsBoundCheck` with the bound `d`. Then the stored odd field `F.oddCandidateOf M 150` has
`FieldRows` with these numbers: every radial and swirl coefficient is its signed slot over
`2ᴰ`, and the numerators are at most `d` in absolute value. -/
theorem FieldRows.of_fieldWordsCheck {F : Data.Field} {M D w d : ℕ} {rad sw : ℕ → ℕ}
    (hw : fieldWordsCheck w D M 150 F rad sw = true)
    (hb : rowsBoundCheck w M d rad sw = true)
    (hrad : ∀ m < M, rad m < 2 ^ (w * 150)) (hsw : ∀ m < M, sw m < 2 ^ (w * 150)) :
    FieldRows (F.oddCandidateOf M 150) D w d rad sw where
  rad_eq := Data.Field.oddCandidateOf_radial_of_wordsCheck hw
  sw_eq := Data.Field.oddCandidateOf_swirl_of_wordsCheck hw
  rad_lt := hrad
  sw_lt := hsw
  rad_le := fun _ hm _ hl ↦ (natAbs_signedSlot_le_of_rowsBoundCheck hb hm hl).1
  sw_le := fun _ hm _ hl ↦ (natAbs_signedSlot_le_of_rowsBoundCheck hb hm hl).2

set_option maxRecDepth 100000 in
-- the kernel reads 90,000 slots a field
/-- **The numerators of the 25 odd inverse fields are at most `2¹¹⁰`**: the 25 kernel checks of
the radial and swirl rows. -/
theorem rowsBound_check : ∀ j < 25, rowsBoundCheck 186 300 (2 ^ 110) (rad j) (sw j) = true := by
  intro j hj
  interval_cases j <;> cega

/-- **The rows of the odd inverse fields are their coefficients**, with the bound `2¹¹⁰` of the
numerators: `FieldRows` for `November.rawInverseOdd j` on the grid `2⁻¹¹¹` in slots of 186
bits, from the kernel checks `fieldWords_check` (`Fields.lean`) and `rowsBound_check`
(`FieldRows.of_fieldWordsCheck`); a row is cut out of its chunk, so it has 150 slots
(`slot_lt`). -/
theorem fieldRows (j : Fin 25) :
    FieldRows (November.rawInverseOdd j) 111 186 (2 ^ 110) (rad j) (sw j) :=
  FieldRows.of_fieldWordsCheck (fieldWords_check j j.isLt) (rowsBound_check j j.isLt)
    (fun _ _ ↦ slot_lt _ _ _) (fun _ _ ↦ slot_lt _ _ _)

end NavierStokes.Nonuniqueness.Exact.OddFields
