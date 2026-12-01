/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorProgram

/-!
# The program of the energy outside the ball of a stored table, for every layout

## Motivation

The energy outside the ball of radius `32` of the field of a stored table is `22³ · 4π` times a
quadratic form of its coefficients with the moments of the cosines on `[arctan (32 / 22), π / 2]`
and of the angular modes (arXiv:2509.25116v3, p. 43: the part of (4.77) of Hou, Wang and Yang
outside the ball; `FiniteRank.integral_compl_ball_tableField_intermediateTable`). Level 8
evaluates the form with rounded moments by a program on packed rows, for its own table with
slots of `25` bits. Which program does it for a table with another slot width?

## The idea

The program is level 8's with the widths as functions of the layout. With `C` the `301 × 150`
integer coefficients of one field and one frame component, `M̂` the rounded matrix of the
angular moments and `Ĵ` the rounded matrix of the moments in the compactified radius, it forms
the rows of `C M̂` and of `Ĵ C` as packed combinations of rows and adds the dot products of the
rows `m`. An entry of `C M̂` is a sum of `150` products of a coefficient below `2 ^ (w - 1)` and
a moment below `2 ^ 57`, so it fits a signed slot of `w + 67` bits; an entry of `Ĵ C` is a sum
of `301` such products and fits `w + 70` bits. For `w = 25` these are level 8's widths `92` and
`95`. The rows of `M̂` are stored in slots of `92` bits. For `w ≤ 25` an entry of `C M̂` fits
these slots and the rows are used as they are; for `w > 25` they are spread to `w + 67` bits.
So level 8's program is the case of its layout by unfolding.

## Main results

Definitions, for every layout `T`, every family of rows and every field `c`:

* `TableLayout.extLeftWidth`, `TableLayout.extRightWidth`: the two slot widths.
* `tableCoefWindow`, `tableExtCoefRow`, `tableExtThetaRow`, `tableExtLeftRow`,
  `tableExtRightRow`, `tableRowDot`, `tableExtValue`: the program.
* `coeffWindow_eq_tableCoefWindow`, `coeffRow_eq_tableExtCoefRow`, `leftRow_eq_tableExtLeftRow`,
  `rightRow_eq_tableExtRightRow`, `rowDot_eq_tableRowDot`, `extValue_eq_tableExtValue` (level
  8's table, all fields and components): level 8's program is the case of its layout, by `rfl`.

## Relations

Level 8's `ExteriorLiterals`, `ExteriorLiterals.thetaRow`, `ExteriorLiterals.betaRow`,
`coeffWindow`, `ExteriorLiterals.coeffRow`, `leftRow`, `rightRow`, `rowDot`, `extValue`,
`intSum`, `slotWindow` (`Profile/FiniteRank/ExteriorProgram.lean`); SymLean's `spread`,
`constSlots`, `packedRowCombination`, `natSum`; `TableLayout` (`TableRowPrograms.lean`). The
values for the stored table of the residuals are in `ExactCert/InverseResidualOutside/`.

## What stays open

A definition proves nothing. That `tableExtValue` is the quadratic form of the signed slots
(level 8's `extValue_eq` for its layout) is in `TableExteriorSound.lean`, and that it bounds the
energy outside the ball (level 8's `integral_integral_exterior_le`) in
`TableExteriorBound.lean`, both for every layout.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (intSum intermediateTableRow)

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The width of the slots of the rows of `C M̂`: `92`, the width of level 8's rows of `M̂`, for
coefficients of at most `25` bits, and `coefWidth + 67` for wider ones. Level 8: `92`. -/
def TableLayout.extLeftWidth (T : TableLayout) : ℕ :=
  cond (Nat.ble T.coefWidth 25) 92 (Nat.add T.coefWidth 67)

/-- The width of the slots of the rows of `Ĵ C` and of the widened coefficients:
`coefWidth + 70`. Level 8: `95`. -/
def TableLayout.extRightWidth (T : TableLayout) : ℕ := Nat.add T.coefWidth 70

/-- The window of the field `c` in the row `rows m`: `150` slots of the coefficient width.
Level 8's `coeffWindow j k m` is the case of its layout and the rows of its component `k`. -/
def tableCoefWindow (T : TableLayout) (rows : ℕ → ℕ) (c m : ℕ) : ℕ :=
  FiniteRank.slotWindow T.coefWidth 150 (150 * c) (rows m)

/-- The row `m` of the coefficients of the field `c` in the slots of the right width, biased by
half the slot. Level 8's `coeffRow`. -/
def tableExtCoefRow (T : TableLayout) (rows : ℕ → ℕ) (c m : ℕ) : ℕ :=
  spread T.coefWidth T.extRightWidth 8 (tableCoefWindow T rows c m) +
    constSlots T.extRightWidth 150 (2 ^ (T.extRightWidth - 1) - 2 ^ (T.coefWidth - 1))

/-- The row `M̂(l, ·)` of the angular moments of the component `k` in the slots of the left
width, biased by half the slot: level 8's row of `92` bits when the left width is `92`, and its
spread to the left width otherwise (the left width is never below `92`). -/
def tableExtThetaRow (L : FiniteRank.ExteriorLiterals) (T : TableLayout) (k : Fin 3) (l : ℕ) : ℕ :=
  cond (Nat.beq T.extLeftWidth 92) (L.thetaRow k l)
    (spread 92 T.extLeftWidth 8 (L.thetaRow k l) +
      constSlots T.extLeftWidth 150 (2 ^ (T.extLeftWidth - 1) - 2 ^ 91))

/-- The row `m` of `C M̂` for the field `c` and the component `k`. Level 8's `leftRow`. -/
def tableExtLeftRow (L : FiniteRank.ExteriorLiterals) (T : TableLayout) (rows : ℕ → ℕ) (k : Fin 3)
    (c m : ℕ) : ℕ :=
  packedRowCombination T.extLeftWidth 150 150 (slotBias T.coefWidth)
    (fun l ↦ slot T.coefWidth l (tableCoefWindow T rows c m)) (tableExtThetaRow L T k)

/-- The row `m` of `Ĵ C` for the field `c`. Level 8's `rightRow`. -/
def tableExtRightRow (L : FiniteRank.ExteriorLiterals) (T : TableLayout) (rows : ℕ → ℕ)
    (c m : ℕ) : ℕ :=
  packedRowCombination T.extRightWidth 150 301 (slotBias 66)
    (fun m' ↦ slot 66 m' (L.betaRow m)) (tableExtCoefRow T rows c)

/-- `∑_l (a_l - 2 ^ (wa - 1)) (b_l - 2 ^ (wb - 1))` over the `150` slots of two rows of the
widths `wa` and `wb`, by natural sums. Level 8's `rowDot` is the case `wa = 92`, `wb = 95`. -/
def tableRowDot (wa wb a b : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.add (natSum 150 fun l ↦ Nat.mul (slot wa l a) (slot wb l b))
      (Nat.mul 150 (2 ^ (wa + wb - 2)))))
    (Int.ofNat (Nat.add (Nat.mul (2 ^ (wb - 1)) (natSum 150 fun l ↦ slot wa l a))
      (Nat.mul (2 ^ (wa - 1)) (natSum 150 fun l ↦ slot wb l b))))

/-- **The exterior program** of the field `c` and the component `k` of a stored table with the
rows `narrow k`: the sum over the rows `m ≤ 300` of the dot products of the rows of `C M̂` and
`Ĵ C`. Level 8's `extValue L j k` is the case of its layout and its rows. -/
def tableExtValue (L : FiniteRank.ExteriorLiterals) (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ)
    (c : ℕ) (k : Fin 3) : ℤ :=
  intSum 301 fun m ↦ tableRowDot T.extLeftWidth T.extRightWidth
    (tableExtLeftRow L T (narrow k) k c m) (tableExtRightRow L T (narrow k) c m)

/-! ### Level 8 is the case of its layout -/

/-- Level 8's `coeffWindow` is `tableCoefWindow` for its layout and its rows. The layout is
written as the term `⟨19, 25, 30⟩` (it is `levelEightLayout` of `TableRowSound.lean`, which the
programs do not import). -/
theorem coeffWindow_eq_tableCoefWindow (j : Fin 19) (k : Fin 3) (m : ℕ) :
    FiniteRank.coeffWindow j k m = tableCoefWindow ⟨19, 25, 30⟩ (intermediateTableRow k) j m :=
  rfl

/-- Level 8's `coeffRow` is `tableExtCoefRow` for its layout and its rows. -/
theorem coeffRow_eq_tableExtCoefRow (j : Fin 19) (k : Fin 3) (m : ℕ) :
    FiniteRank.ExteriorLiterals.coeffRow j k m =
      tableExtCoefRow ⟨19, 25, 30⟩ (intermediateTableRow k) j m :=
  rfl

/-- Level 8's `leftRow` is `tableExtLeftRow` for its layout and its rows. -/
theorem leftRow_eq_tableExtLeftRow (L : FiniteRank.ExteriorLiterals) (j : Fin 19) (k : Fin 3)
    (m : ℕ) :
    L.leftRow j k m = tableExtLeftRow L ⟨19, 25, 30⟩ (intermediateTableRow k) k j m :=
  rfl

/-- Level 8's `rightRow` is `tableExtRightRow` for its layout and its rows. -/
theorem rightRow_eq_tableExtRightRow (L : FiniteRank.ExteriorLiterals) (j : Fin 19) (k : Fin 3)
    (m : ℕ) :
    L.rightRow j k m = tableExtRightRow L ⟨19, 25, 30⟩ (intermediateTableRow k) j m :=
  rfl

/-- Level 8's `rowDot` is `tableRowDot` for the widths `92` and `95`. -/
theorem rowDot_eq_tableRowDot (a b : ℕ) : FiniteRank.rowDot a b = tableRowDot 92 95 a b :=
  rfl

/-- **Level 8's exterior program is the case of its layout**: for every field `j` and
component `k` of its table, `extValue L j k` is `tableExtValue` for the layout `⟨19, 25, 30⟩`
and its rows. -/
theorem extValue_eq_tableExtValue (L : FiniteRank.ExteriorLiterals) (j : Fin 19) (k : Fin 3) :
    FiniteRank.extValue L j k = tableExtValue L ⟨19, 25, 30⟩ intermediateTableRow j k :=
  rfl

end NavierStokes.Nonuniqueness.Exact.InverseResidual
