/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualRows

/-!
# Data rows of a residual program with `L` angular modes

## Motivation

The residual program reads each coefficient array of a candidate as packed rows of signed slots
of width 224, numerators over `2^120`. Level 8 fixes 150 slots per row. The coefficients of a
profile are binary64 words. How does a row of `L` words become such a row, and what must the
kernel check so that the rows stand for the coefficients?

## The idea

`dataArray L M' row` reads `M'` packed rows as an array of rationals, and `PackedData L M' row`
says that the rows fit their slots and that every slot is at most `2^125`, which is what the
first stage of a factor row needs. A row of words gives a row of numerators rounded toward zero
(`truncRowOf`). A stored row passes `dataCheck` against its words when every slot is the
truncated numerator of its word (`CAS.Numerics.gridSlotTruncCheck`) and at most `2^125`. Then
the values of the words are within `2^-120` of the row (`abs_value_sub_dataArray_le`), and the
rows are packed data (`packedData_of_guardCheck`). The polar rows are not read from words. They
are the rounded polar overwrite of the radial rows (`polarRoundRowOf`), and the kernel checks
them with level 8's stencil test `polarStencilCheck`, which is stated for every `L`.

## Main results

All for every `L` and every number of rows (scope: all).

* `dataArray`, `cast_dataArray`, `PackedData`: the array of packed rows.
* `truncRowOf`, `polarRoundRowOf`: the rows that are stored.
* `guardCheck`, `dataCheck`: the finite tests.
* `natAbs_le_of_guardCheck`, `packedData_of_guardCheck`, `abs_value_sub_dataArray_le`.

## Relations

These are the general forms of `rowArray`, `PackedRows`, `truncGridRow`, `polarRoundRow`,
`guardRowCheck`, `dataRowCheck`, `packedRows_of_guardRowCheck` and
`abs_publishedCoefficient_sub_rowArray_le` of `NavierStokes.SpectralProfile`, which are the case
`L = 150`; the links for the array and the predicate are `rowArray_eq_dataArray` and
`packedRows_iff_packedData`. Level 8 reads the words of a row from one packed number; here they
are a function of the slot, so that any layout of the words can be used. `Residual.Program`
states its error bounds for `dataArray` and `PackedData`.

## What stays open

`polarRoundRowOf` is not proved to pass the stencil test. It only produces the stored rows, and
the test of the stored rows is what the proof uses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics NavierStokes.SpectralProfile

/-- The coefficient array of `M'` packed data rows of `L` slots of width 224 over `2^120`. -/
def dataArray (L M' : ℕ) (row : ℕ → ℕ) (m : Fin M') (l : Fin L) : ℚ :=
  (signedSlot 224 l (row m) : ℚ) / 2 ^ 120

/-- The real value of an entry of `dataArray` is the signed slot over `2^120`, for every `L`. -/
theorem cast_dataArray {L M' : ℕ} {row : ℕ → ℕ} (m : Fin M') (l : Fin L) :
    ((dataArray L M' row m l : ℚ) : ℝ) = (signedSlot 224 l (row m) : ℝ) / 2 ^ 120 := by
  simp [dataArray]

/-- `M'` packed data rows of `L` slots of width 224, with slots bounded by `2^125`. -/
def PackedData (L M' : ℕ) (row : ℕ → ℕ) : Prop :=
  (∀ m < M', row m < 2 ^ (224 * L)) ∧
    ∀ m < M', ∀ l < L, (signedSlot 224 l (row m)).natAbs ≤ 2 ^ 125

/-- Level 8's array of packed rows is the case of 150 slots. -/
theorem rowArray_eq_dataArray (M' : ℕ) (row : ℕ → ℕ) : rowArray M' row = dataArray 150 M' row :=
  rfl

/-- Level 8's packed rows are the case of 150 slots. -/
theorem packedRows_iff_packedData (M' : ℕ) (row : ℕ → ℕ) :
    PackedRows M' row ↔ PackedData 150 M' row := Iff.rfl

/-- The `L` words `word l` of a row as numerators on the grid `2^-120`, rounded toward zero, in
biased slots of width 224. -/
def truncRowOf (L : ℕ) (word : ℕ → ℕ) : ℕ :=
  packSlots 224 L fun l ↦ biasedGridWord 224 120 (word l)

/-- The polar row `m` from the radial rows `row` (with `M` rows of `L` slots): the polar
overwrite `-(3 x_m + m x_(m-1) - (m + 1) x_(m+1)) / (2 μ_l)` with `μ_l = (2l + 2)(2l + 3)`,
rounded to the nearest integer, in biased slots. The three radial rows are read once. -/
def polarRoundRowOf (L M : ℕ) (row : ℕ → ℕ) (m : ℕ) : ℕ :=
  let r₀ := row (m - 1)
  let r₁ := row m
  let r₂ := row (m + 1)
  packSlots 224 L fun l ↦
    let X : ℕ → ℕ → ℤ := fun i r ↦
      ((cond (Nat.blt i M) (slot 224 l r) (slotBias 224) : ℕ) : ℤ) - slotBias 224
    let μ : ℤ := (2 * l + 2) * (2 * l + 3)
    let N : ℤ := (m + 1) * X (m + 1) r₂ - 3 * X m r₁ - m * X (m - 1) r₀
    Int.toNat ((N + μ) / (2 * μ) + slotBias 224)

/-- The guard of a row: every one of its `L` signed slots is at most `2^125`. -/
def guardCheck (L row : ℕ) : Bool :=
  natAll L fun l ↦ Nat.ble (slotAbs 224 l row) (2 ^ 125)

/-- The check of a stored data row against its `L` words: every slot is the truncated numerator
of its word on the grid `2^-120`, and the guard. -/
def dataCheck (L row : ℕ) (word : ℕ → ℕ) : Bool :=
  natAll L (fun l ↦ gridSlotTruncCheck 224 120 row l (word l)) && guardCheck L row

/-- A passing guard bounds the `L` signed slots of a row by `2^125` in absolute value. -/
theorem natAbs_le_of_guardCheck {L row : ℕ} (h : guardCheck L row = true) {l : ℕ}
    (hl : l < L) : (signedSlot 224 l row).natAbs ≤ 2 ^ 125 := by
  have h2 : slotAbs 224 l row ≤ 2 ^ 125 := Nat.le_of_ble_eq_true (natAll_spec h hl)
  have h3 := cast_slotAbs 224 l row
  rw [Int.abs_eq_natAbs] at h3
  have h4 : slotAbs 224 l row = (signedSlot 224 l row).natAbs := by exact_mod_cast h3
  omega

/-- Rows that fit their `L` slots and pass the guard are packed data of the program. -/
theorem packedData_of_guardCheck {L M' : ℕ} {row : ℕ → ℕ}
    (hlt : ∀ m < M', row m < 2 ^ (224 * L)) (h : ∀ m < M', guardCheck L (row m) = true) :
    PackedData L M' row :=
  ⟨hlt, fun m hm _ hl ↦ natAbs_le_of_guardCheck (h m hm) hl⟩

/-- The values of the words `word m l` are within `2^-120` of rows that pass `dataCheck`, for
every `L` and every number of rows. -/
theorem abs_value_sub_dataArray_le {L M' : ℕ} {row : ℕ → ℕ} {word : ℕ → ℕ → ℕ}
    (h : ∀ m < M', dataCheck L (row m) (word m) = true) (m : Fin M') (l : Fin L) :
    |((binary64DyadicValue (word m l) : ℚ) : ℝ) - ((dataArray L M' row m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 120 := by
  have hm := h m m.isLt
  simp only [dataCheck, Bool.and_eq_true] at hm
  have hs := natAll_spec hm.1 l.isLt
  rw [cast_dataArray]
  exact abs_binary64DyadicValue_sub_signedSlot_le hs

/-- A row that passes `dataCheck` passes the guard. -/
theorem guardCheck_of_dataCheck {L row : ℕ} {word : ℕ → ℕ}
    (h : dataCheck L row word = true) : guardCheck L row = true :=
  (Bool.and_eq_true_iff.mp h).2

end NavierStokes.Nonuniqueness.Exact.Residual
