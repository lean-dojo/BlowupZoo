/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallTable
public import NavierStokes.Nonuniqueness.Ball.QMatrix.PairNodes

/-!
# The programs of the rows of a stored table at a node of the ball rule

## Motivation

The certificate of the residuals of the inverse fields of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.77), p. 43) compares the forcing `Q ψ̄_j` on the ball with a field `P_j`
given by a stored table of coefficients on `cos 2mβ Θ_{k,l}(θ)`. Level 8 has the program that
turns its own table into rows of the node kernel. Which programs does the kernel run when the
table, the number of fields, the width of a stored coefficient and its grid are arguments?

## The idea

At the node `r = 32 u / v` the compactified radius `β = arctan (r / 22)` has rational `cos 2β`
and `sin 2β`, and frame component `k` of the field of a table is
`(cos² β / sin β) ∑_l (∑_m c_{k m l} cos 2mβ) Θ_{k,l}(θ)`. Level 8 computes the inner sums for all
fields and all `l` at once, as one packed combination of the stored rows with the modes
`2 ^ 100 cos 2mβ` of the node, multiplies by the weight `2 ^ 79 cos² β / sin β`, rounds to the
grid `2 ^ (-47)`, and places every coefficient at the two slots of its frequency in a two-sided
row of the node kernel.

The widths in level 8's program are those of its table: numerators below `2 ^ 24` on the grid
`2 ^ (-30)`, `19` fields. For a table with numerators of `w` bits on the grid `2 ^ (-g)` and `n`
fields the same program has `150 n` slots, wide slots of `w + 110` bits (a sum of `301` products
of a mode below `2 ^ 100` and a numerator), the shift `g + 132` (from the scale
`2 ^ 100 · 2 ^ 79 · 2 ^ g` to `2 ^ 47`) and product slots of `g + 234` bits. The programs here
are level 8's with these four numbers computed from a layout `(n, w, g)` and with the stored
rows as an argument, and nothing else changed.

This module has the definitions that a certificate module evaluates, and nothing else, so that a
change in a proof about the programs does not make the kernel repeat a node.

## Main results

Definitions only (scope: all layouts, all stored rows, all nodes).

* `TableLayout`, with `slots`, `wideWidth`, `shift`, `prodWidth`: the layout of a stored table.
* `tableSpreadRow T row`: a stored row in wide slots (the specification of the wide literal).
* `tableFirstStage T rows u v`: the sums over `m` for all fields and angular modes.
* `tableCoefRows T rows u v`: the coefficients of the angular modes at the node.
* `tablePack T B W a k`, `tableRowsOf T W B0 B1 B2 a`, `nodeTableRows T rows u v a`: the rows of
  the node kernel for the field `a`.
* `tableAbsOf T B W a`, `tableAbsOk T W B0 B1 B2 cap`, `nodeTableAbsOk T rows u v cap`: the
  sums of absolute values of the coefficients at the node and their test against a cap.

## Relations

Level 8's programs are the case of the layout `⟨19, 25, 30⟩` and of its stored rows:
`spreadTableRow`, `ballFirstStage`, `ballPRows`
(`Profile/FiniteRank/IntermediateBallNodes.lean`), `evenTablePack`, `evenTableRows`,
`evenTableAbs` (`IntermediateBallTable.lean`), `evenTablePackOf`, `evenTableRowsOf`,
`evenTabAbsOk` (`Ball/QGram/EvenTableNodes.lean`). The equations are in
`Exact/InverseResidual/TableRowSound.lean`, with the proofs about the programs. Used as they
are: `ballModeRows`, `ballWeight` (functions of the node only), `elemPackPN`, `evenBallFreq`,
`slotWindow`, `TableRows`, and SymLean's `packedRowCombination`, `spread`, `constSlots`,
`natSum`, `natAll`. The rows of the field with the opposite sign are `TableRows.mapRows Int.neg`
(`Ball/QGram/VelCrossNodes.lean`). `Exact/InverseResidual/BallPrograms.lean` runs these programs
on the November table.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (TableRows natAll)
open NavierStokes.Nonuniqueness.FiniteRank (ballModeRows ballWeight elemPackPN evenBallFreq
  slotWindow)

/-- **The layout of a stored table** of the class of level 8's intermediate tables (`301` radial
modes `cos 2mβ`, `150` angular modes for each of the three frame components). Row `m` of a
component holds the coefficient of `cos 2mβ Θ_{k,l}(θ)` of the field `a` in the slot
`150 a + l`, as a signed integer of `coefWidth` bits; the coefficient is this integer over
`2 ^ grid`. Level 8's table has the layout `⟨19, 25, 30⟩`. -/
structure TableLayout where
  /-- The number of fields. -/
  fields : ℕ
  /-- The width in bits of a stored coefficient slot (signed, biased by half the slot). -/
  coefWidth : ℕ
  /-- The grid: a coefficient is its stored integer over `2 ^ grid`. -/
  grid : ℕ

/-- The number of slots of a row: `150` angular modes for each field. Level 8: `2850`. -/
def TableLayout.slots (T : TableLayout) : ℕ := Nat.mul 150 T.fields

/-- The width of a wide slot, which holds a sum over `m ≤ 300` of a coefficient times a mode
below `2 ^ 100`: `coefWidth + 110`. Level 8: `135`. -/
def TableLayout.wideWidth (T : TableLayout) : ℕ := Nat.add T.coefWidth 110

/-- The shift from the scale `2 ^ 100 · 2 ^ 79 · 2 ^ grid` of a first-stage value times the
weight to the grid `2 ^ (-47)` of the coefficients at a node: `grid + 132`. Level 8: `162`. -/
def TableLayout.shift (T : TableLayout) : ℕ := Nat.add T.grid 132

/-- The width of a slot of the product of the first stage with the weight: `grid + 234`, which
is `shift + 102`. Level 8: `264`. -/
def TableLayout.prodWidth (T : TableLayout) : ℕ := Nat.add T.grid 234

/-- A stored row of narrow slots (`T.coefWidth` bits) spread to the wide slots
(`T.wideWidth` bits) and biased by half a wide slot. A wide literal is correct when it is this
row. Generalizes level 8's `spreadTableRow k m`, which is
`tableSpreadRow ⟨19, 25, 30⟩ (intermediateTableRow k m)`. -/
def tableSpreadRow (T : TableLayout) (row : ℕ) : ℕ :=
  Nat.add (spread T.coefWidth T.wideWidth 12 (slotWindow T.coefWidth T.slots 0 row))
    (constSlots T.wideWidth T.slots (2 ^ (T.wideWidth - 1) - 2 ^ (T.coefWidth - 1)))

/-- **The first stage.** For the wide rows `rows m`, `m ≤ 300`, of one frame component: the
biased sums `∑_{m ≤ 300} C_{a m l} (2 ^ 100 cos 2mβ)` in the slot `150 a + l`, for all fields
and angular modes at once, at the node `r = 32 u / v`. One packed combination of the stored rows
with the modes of the node. Generalizes level 8's `ballFirstStage k u v`, which is
`tableFirstStage ⟨19, 25, 30⟩ (intermediateWideRow k) u v`. -/
def tableFirstStage (T : TableLayout) (rows : ℕ → ℕ) (u v : ℕ) : ℕ :=
  packedRowCombination T.wideWidth T.slots 301 (2 ^ 102)
    (fun m ↦ slot 104 m (ballModeRows u v).1) rows

/-- **The coefficients at a node.** The coefficients of the angular modes `Θ_{k,l}` of one frame
component of all fields of the table at the node `r = 32 u / v`, on the grid `2 ^ (-47)`: slot
`150 a + l` (of `T.prodWidth` bits) is `round (c W / 2 ^ T.shift) + W` for the first-stage value
`c` and the weight `W = ballWeight u v`. Generalizes level 8's `ballPRows k u v`, which is
`tableCoefRows ⟨19, 25, 30⟩ (intermediateWideRow k) u v`. -/
def tableCoefRows (T : TableLayout) (rows : ℕ → ℕ) (u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (spread T.wideWidth T.prodWidth 12
      (slotWindow T.wideWidth T.slots 0 (tableFirstStage T rows u v)))
      (constSlots T.prodWidth T.slots (2 ^ T.shift - 2 ^ (T.wideWidth - 1)))) (ballWeight u v))
      (constSlots T.prodWidth T.slots (2 ^ (T.shift - 1))))
    T.shift) (constSlots T.prodWidth T.slots (2 ^ 102 - 1))

/-- **The packed row of a frame component of a field.** From the row `B` of the coefficients at
a node (`tableCoefRows`) and the weight `W` that offsets its slots: the two-sided row of the
component `k` of the field `a` on the window `300` and the grid `2 ^ (-48)`, as the difference
of two sums in `ℕ` of the elementary rows of its `150` coefficients. Generalizes level 8's
`evenTablePackOf B W a k`, the case of the product width `264`. -/
def tablePack (T : TableLayout) (B W a : ℕ) (k : Fin 3) : ℤ :=
  Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((k : ℕ) = 0)) (evenBallFreq k l)
      (Nat.sub (slot T.prodWidth (150 * a + l) B) W)
      (Nat.sub W (slot T.prodWidth (150 * a + l) B))) -
    Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((k : ℕ) = 0)) (evenBallFreq k l)
      (Nat.sub W (slot T.prodWidth (150 * a + l) B))
      (Nat.sub (slot T.prodWidth (150 * a + l) B) W))

/-- **The table rows of a field from the three coefficient rows and the weight.** The radial
component is a cosine row, the polar and the swirl components are sine rows, the other three
rows vanish; a field `a ≥ T.fields` has zero rows. With the rows as arguments compiled code
forms them once per node. Generalizes level 8's `evenTableRowsOf W B0 B1 B2 a`. -/
def tableRowsOf (T : TableLayout) (W B0 B1 B2 a : ℕ) : TableRows :=
  if a < T.fields then
    ⟨tablePack T B0 W a 0, 0, 0, tablePack T B1 W a 1, 0, tablePack T B2 W a 2⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- **The table rows of the field `a` at the node `r = 32 u / v`**, for the wide rows
`rows k m` of the three components. Generalizes level 8's `evenTableRows u v a`, which is
`nodeTableRows ⟨19, 25, 30⟩ intermediateWideRow u v a`. -/
def nodeTableRows (T : TableLayout) (rows : Fin 3 → ℕ → ℕ) (u v a : ℕ) : TableRows :=
  tableRowsOf T (ballWeight u v) (tableCoefRows T (rows 0) u v) (tableCoefRows T (rows 1) u v)
    (tableCoefRows T (rows 2) u v) a

/-- The sum `∑_l (|c_l| + 1)` of the `150` coefficients of one frame component of the field `a`
at a node, on the grid `2 ^ (-47)`, from the row `B` of the coefficients and the weight `W`.
It bounds the angular series of the component. Generalizes level 8's `evenTableAbs u v a k`. -/
def tableAbsOf (T : TableLayout) (B W a : ℕ) : ℕ :=
  natSum 150 fun l ↦ Nat.sub (slot T.prodWidth (150 * a + l) B) W +
    Nat.sub W (slot T.prodWidth (150 * a + l) B) + 1

/-- The test that the sums `tableAbsOf` of the three components of every field are at most
`cap`. Generalizes level 8's `evenTabAbsOk p i`, the case of `19` fields and the cap
`2 ^ 51`. -/
def tableAbsOk (T : TableLayout) (W B0 B1 B2 cap : ℕ) : Bool :=
  natAll T.fields fun a ↦ Nat.ble (tableAbsOf T B0 W a) cap &&
    Nat.ble (tableAbsOf T B1 W a) cap && Nat.ble (tableAbsOf T B2 W a) cap

/-- The test `tableAbsOk` at the node `r = 32 u / v`, for the wide rows `rows k m` of the three
components. -/
def nodeTableAbsOk (T : TableLayout) (rows : Fin 3 → ℕ → ℕ) (u v cap : ℕ) : Bool :=
  tableAbsOk T (ballWeight u v) (tableCoefRows T (rows 0) u v) (tableCoefRows T (rows 1) u v)
    (tableCoefRows T (rows 2) u v) cap

end NavierStokes.Nonuniqueness.Exact.InverseResidual
