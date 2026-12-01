/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel

/-!
# The table rows of a residual column at a node of the ball rule, from the row programs

## Motivation

In the ball of radius `32` a raw residual column of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) is `Q ψ̄_j + T_j`, and the table part
`T_j = (𝓛^U - λ) Φ_j - ∇p_j - μ_j v` is known through tables in the compactified radius. The row
programs of `Exact/OddPrograms/` give, at any angle `β` whose words a literal holds, the rows in
`θ` of the residual table of `Φ_j` and of the weighted velocity table of the eigenfunction, as
packed integers. The node kernel of the ball (`wideNodeOut`, `NodePrograms.lean`) takes a table
as six two-sided rows of `799` slots on the grid `2 ^ (-48)` that hold minus the frame
components of the field. Which program turns the first into the second at the node
`r = 32 u / v`?

## The idea

The frame component `k` of `T_j` at the radius `r = 22 tan β` is `cos² β / sin β` times the
value of its table, and the table is the series in `θ` of one row: a cosine row for the radial
component, a sine row for the two others. So the program works on rows.

* It combines the two rows. The residual row `X` is on the scale `22² · 2^222`, the velocity row
  `Y` on the scale `2^80`, and `μ_j` is an integer `m` over `2^61` (a binary64 number of the
  authors' file). So `2^61 X - 484 · 2^142 m Y` is the row of the table of `T_j` on the scale
  `484 · 2^283`, slot by slot, once `Y` (window `300`) is moved to the middle of the window
  `1001`.
* It multiplies by the weight. `2^88 cos² β / (484 sin β) = 2^88 v² / (64 u √D)` with
  `D = 121 v² + 256 u²` is rounded down by an integer square root (`tableWeight`), the product
  is rounded from `2^323` to `1` and negated: the row of minus the frame component on the grid
  `2 ^ (-48)`, still `2003` slots of width `640`.
* It keeps the frequencies `0, …, 399` and writes the two-sided row of `799` slots of width
  `128` from them: the slot `399 + f` holds the coefficient of the frequency `f`, and the slot
  `399 - f` the same number for a cosine row, its negative for a sine row. So the row is exactly
  symmetric or antisymmetric, whatever the rounding did.

Two sums go with a row: the sum of the absolute values of the kept half, which bounds the
series, and the sum over the `602` slots above the frequency `399`, which is what the cut
drops.

This module has the definitions that a certificate module evaluates, and nothing else.

## Main results

Definitions only (scope: `rowTable`, `rowSumsOk` and the steps before them for any three packed
rows of `2003` slots of width `640`; the rest for all pairs of records of the row program with
rows of that width, all nodes, all multipliers on the grid `2^-61`).

* `tableWeight u v`: the weight of the node, over `484`, on the grid `2^-88`.
* `columnRow KR KE m a j k`: the row of the table of a column on the scale `484 · 2^283`.
* `scaledRow Ω Z`, `halfRow P`, `mirrorRow sine H` (with `narrowDigit`, `packUp`, `packDown`,
  `mirrorOf`): the three steps to a row of the kernel.
* `rowTable Ω Z`: the six rows of the table of any three rows `Z 0`, `Z 1`, `Z 2`;
  `columnTable KR KE m Ω a j`: the table of a column, `rowTable` at its rows `columnRow`.
* `halfSum P`, `tailSum P`, `rowSumsOk Ω Z capH capT`: the two sums of a row and their test for
  three rows; `columnSumsOk KR KE m Ω a j capH capT`: the test at the rows of a column.

## Relations

`OddPrograms.RowKernel.residualRow` (`Exact/OddPrograms/RowPrograms.lean`),
`RowKernel.weightedVelocityRow` (`VelocityRowPrograms.lean`); `FiniteRank.ballNodeDen`
(`Profile/FiniteRank/IntermediateBallNodes.lean`), whose `ballWeight` is the weight
`2^79 cos² β / sin β` of level 8's tables; `Ball.TableRows` (`Ball/QGram/TableKernel.lean`) and
SymLean's signed packed rows. The meaning of the rows is in `TableRowSound.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (TableRows)
open NavierStokes.Nonuniqueness.FiniteRank (ballNodeDen)
open NavierStokes.Nonuniqueness.Exact.OddPrograms

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- `2^88 cos² β / (484 sin β)` at the node `r = 32 u / v`, where `tan β = 16 u / (11 v)`: it is
`2^88 v² / (64 u √D)` with `D = 121 v² + 256 u²`, rounded down by an integer square root. -/
def tableWeight (u v : ℕ) : ℕ :=
  Nat.sqrt (Nat.div (Nat.mul (Nat.mul (Nat.mul v v) (Nat.mul v v)) (Nat.pow 2 176))
    (Nat.mul (Nat.mul 4096 (Nat.mul u u)) (ballNodeDen u v)))

/-- **The row of the component `k` of the table of a column on the scale `484 · 2^283`**, at
the node `a` of the two records: `2^61` times the residual row of the field `j` of `KR` less
`484 · 2^142 m` times the weighted velocity row of the field `0` of `KE`, moved up by `701`
slots to the middle of the `2003` slots. With the multiplier `μ = m / 2^61` this is the row of
the residual table less `μ` times the weighted velocity table. -/
def columnRow (KR KE : RowKernel) (m : ℤ) (a j k : ℕ) : ℤ :=
  Int.sub (Int.mul (Int.ofNat (Nat.pow 2 61)) (KR.residualRow a j k))
    (Int.mul (Int.mul m (Int.ofNat (Nat.mul 484 (Nat.pow 2 142))))
      (zUp 640 701 (KE.weightedVelocityRow a 0 k)))

/-- A row `Z` on the scale `484 · 2^283` times the weight `Ω` on the grid `2^-88`, rounded to
the grid `2 ^ (-48)` and negated: `2003` slots of width `640`. -/
def scaledRow (Ω : ℕ) (Z : ℤ) : ℤ := Int.neg (zRound 640 2003 323 (Int.mul Z (Int.ofNat Ω)))

/-- The slots of the frequencies `0, …, 399` of a row of `2003` slots: `400` slots of width
`640`. -/
def halfRow (P : ℤ) : ℤ := zRestrict 640 2003 1001 400 P

/-- The digit of the slot `f` of a half row in its biased form `Xb` (every slot holds its value
plus `2^639`): the value plus `2^127`, a natural number below `2^128` for values that fit `128`
bits. -/
def narrowDigit (Xb f : ℕ) : ℕ :=
  Nat.sub (Nat.add (slot 640 f Xb) (Nat.pow 2 127)) (Nat.pow 2 639)

/-- The digits of the slots `0, …, 399` of a biased half row in slots of width `128`, the slot
`f` at the place `f`: `∑_f d_f 2^(128 f)`, by Horner steps from the top slot. -/
def packUp (Xb : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun g acc ↦ Nat.add (Nat.shiftLeft acc 128) (narrowDigit Xb (Nat.sub 399 g))) 400

/-- The digits of the slots `0, …, 399` of a biased half row in slots of width `128` in the
opposite order, the slot `f` at the place `399 - f`: `∑_f d_f 2^(128 (399 - f))`, by Horner
steps from the slot `0`. -/
def packDown (Xb : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0
    (fun g acc ↦ Nat.add (Nat.shiftLeft acc 128) (narrowDigit Xb g)) 400

/-- The two-sided row from a half row `H` and its biased form `Xb`: with `U = ∑_f c_f 2^(128 f)`
and `D = ∑_f c_f 2^(128 (399 - f))` (the two packings less their bias rows), the row is
`2^(128 · 399) U - D` for a sine row and `2^(128 · 399) U + D - 2^(128 · 399) c_0` for a cosine
row. -/
def mirrorOf (sine : Bool) (H : ℤ) (Xb : ℕ) : ℤ :=
  cond sine
    (Int.sub (zUp 128 399 (Int.sub (Int.ofNat (packUp Xb)) (zBias 128 400)))
      (Int.sub (Int.ofNat (packDown Xb)) (zBias 128 400)))
    (Int.sub (Int.add (zUp 128 399 (Int.sub (Int.ofNat (packUp Xb)) (zBias 128 400)))
      (Int.sub (Int.ofNat (packDown Xb)) (zBias 128 400))) (zUp 128 399 (zSlot 640 400 0 H)))

/-- **The two-sided row of the kernel from a half row.** For the half row `H` (the frequencies
`0, …, 399` in `400` slots of width `640`, every value within `128` bits): the row of `799`
slots of width `128` with the coefficient of the frequency `f` at the slot `399 + f` and, at
the slot `399 - f`, the same number (`sine = false`) or its negative (`sine = true`); a sine row
has `0` at the slot `399`. The slots are moved by Horner steps on natural numbers
(`packUp`, `packDown`): a sum of `400` shifted integers gives the same row, but the kernel's
evaluator slows down on thousands of large numbers that end in zero bits (measured: `45` rows
`48` s against `0.6` s). -/
def mirrorRow (sine : Bool) (H : ℤ) : ℤ :=
  mirrorOf sine H (Int.toNat (Int.add H (zBias 640 400)))

/-- **The six rows of the table of three packed rows**, for the weight `Ω`: the cosine row of
the radial component from `Z 0` and the sine rows of the polar and the azimuthal component
from `Z 1` and `Z 2`; the other three rows vanish. The rows hold minus the weighted rows,
because the kernel subtracts a table. -/
def rowTable (Ω : ℕ) (Z : ℕ → ℤ) : TableRows :=
  ⟨mirrorRow false (halfRow (scaledRow Ω (Z 0))), 0, 0,
    mirrorRow true (halfRow (scaledRow Ω (Z 1))), 0,
    mirrorRow true (halfRow (scaledRow Ω (Z 2)))⟩

/-- **The six rows of the table of the column `j` at a node**, for the weight `Ω`: `rowTable`
at the three rows of the column. They hold minus the frame components of its table part. -/
def columnTable (KR KE : RowKernel) (m : ℤ) (Ω a j : ℕ) : TableRows :=
  rowTable Ω (columnRow KR KE m a j)

/-- The sum of the absolute values of the slots of the frequencies `0, …, 399` of a row. -/
def halfSum (P : ℤ) : ℕ := zAbsSum 640 400 (halfRow P)

/-- The sum of the absolute values of the `602` slots above the frequency `399` of a row: what
the cut to the window `399` drops on one side. -/
def tailSum (P : ℤ) : ℕ := zAbsSum 640 602 (zRestrict 640 2003 1401 602 P)

/-- The test of the sums of three packed rows for the weight `Ω`: every kept half adds up to at
most `capH` and every dropped tail to at most `capT`, in units of `2 ^ (-48)`. -/
def rowSumsOk (Ω : ℕ) (Z : ℕ → ℤ) (capH capT : ℕ) : Bool :=
  natAll 3 fun k ↦
    Nat.ble (halfSum (scaledRow Ω (Z k))) capH && Nat.ble (tailSum (scaledRow Ω (Z k))) capT

/-- The test of the sums of the three rows of the column `j` at a node: `rowSumsOk` at the rows
of the column. -/
def columnSumsOk (KR KE : RowKernel) (m : ℤ) (Ω a j capH capT : ℕ) : Bool :=
  rowSumsOk Ω (columnRow KR KE m a j) capH capT

end NavierStokes.Nonuniqueness.Exact.OddBall
