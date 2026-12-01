/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallStagePrograms
public import NavierStokes.Nonuniqueness.Determinant.OddBallTables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramRows
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms

/-!
# The kernel programs of the table rows of a stored odd field at a node of the ball rule

## Motivation

The cross matrix `X` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 40 and 46) pairs the fields `Q ψ̄_a` with the 25 odd inverse fields `Φ_b`
over the ball of radius 32. The node kernel of the ball rule takes a field as six rows of
coefficients of `cos (k θ)` and `sin (k θ)`. Which program turns the rounded first stage of a
stored odd field at a node (`BallStagePrograms.lean`) into these rows?

## The idea

The first stage has, for each component, 150 slots: the scaled column sums of the 150 spherical
columns. A frame component is a sum of 150 angular modes, and the coefficient of a mode is a
sum over the columns of the scaled column sum times a conversion number
(`Eigenpair.ballConv`). So one packed product a component does the conversion: the rounded
first stage against stored columns of integers near `2^g` times the conversion numbers. This
is the program inside level 8's `massCombined`, with other columns. The swirl has no
conversion, and it goes through the same program with a multiple of the identity.

The result is rounded to the grid `2^-47` of the table kernel into slots of 256 bits
(`ballCoefRow`), and the 150 coefficients of a component are placed at the two slots of their
frequencies in a two-sided row of 601 slots, as level 8 does for its odd tables (`rowPackOf`,
`ballTableRowsOf`). The row holds minus the coefficients: the table kernel subtracts a table.

Two tests go with the rows. `ballTableAbsOk` bounds the sum of the absolute values of the
coefficients of a field at a node, so that the rows fit their slots and the exact function has
a bound. `ballConvCheck` compares stored conversion columns with the exact numerators of the
conversion numbers over `2^600`, entry by entry, in natural numbers.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (scope: all nodes, all stored columns, all data rows, all shifts).

* `ballCoefRow`: the 150 coefficients of a component from its rounded first stage.
* `rowPackOf`, `ballTableRowsOf`, `ballTableRows`: the six rows of the table kernel.
* `ballAbsOf`, `ballTableAbsOk`: the sum of the absolute coefficients and its test.
* `nearCheck`, `ballConvNear`, `ballConvColOk`, `ballConvCheck`: the test of stored conversion
  columns.

## Relations

`ballStage` is in `BallStagePrograms.lean`. `roundRowOf` (`Exact/Trial/MassRowPrograms.lean`),
`massSpread`, `massWidth` (`Profile/FiniteRank/MassGramRows.lean`), `Determinant.oddBallPN`,
`Determinant.oddBallFreq` (`Determinant/OddBallTables.lean`, `OddBallRows.lean`),
`Ball.TableRows` and SymLean's `packedRowCombination`, `slot`, `slotBias`, `natSum`, `natAll`
are used as they are. `rowPackOf` is level 8's `Determinant.oddBallRowPack` with the slot
width, the offset, the slot of a coefficient and the frequency as arguments (an `example` in
`BallRowSound.lean`); `ballAbsOf` is the twin of `InverseResidual.tableAbsOf`
(`Exact/InverseResidual/TableRowPrograms.lean`). The meaning of the rows is proved in
`BallRowSound.lean`, the meaning of `ballConvCheck` in `BallConvRows.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Determinant (oddBallPN oddBallFreq)
open NavierStokes.Nonuniqueness.Ball (TableRows)

/-! ### The coefficients of the angular modes -/

/-- The coefficients of the 150 angular modes of one component of one field at the node, times
`2^(47-σ)`, rounded: slot `149 - j` of 256 bits holds the coefficient `j` plus `2^255`. `X` is
the rounded first stage of the component, `col l'` the stored conversion column `l'`, and the
shift is `sh = (D - r) + g + σ - 47`. -/
def ballCoefRow (sh : ℕ) (col : ℕ → ℕ) (X : ℕ) : ℕ :=
  roundRowOf massWidth 256 sh 8 150
    (packedRowCombination massWidth 150 150 (slotBias 67)
      (fun l ↦ slot massWidth l (massSpread X)) col)

/-! ### The six rows -/

/-- Level 8's `oddBallRowPack` with the slot width `wd`, the offset `bias`, the slot `idx l`
of the coefficient `l` and its frequency `freq l` as arguments: the two-sided row of 601 slots
of 128 bits of the coefficients `-c_l`, `c_l = slot wd (idx l) P - bias`, as the difference of
two sums in `ℕ`. -/
def rowPackOf (wd bias : ℕ) (idx freq : ℕ → ℕ) (P : ℕ) (cosRow : Bool) : ℤ :=
  Int.sub
    (Int.ofNat (natSum 150 fun l ↦ oddBallPN cosRow (freq l)
      (Nat.sub bias (slot wd (idx l) P)) (Nat.sub (slot wd (idx l) P) bias)))
    (Int.ofNat (natSum 150 fun l ↦ oddBallPN cosRow (freq l)
      (Nat.sub (slot wd (idx l) P) bias) (Nat.sub bias (slot wd (idx l) P))))

/-- The six rows from the three coefficient rows: a cosine row for the radial component, sine
rows for the polar component and the swirl, the other three rows zero. With the coefficient
rows as arguments compiled code forms them once. -/
def ballTableRowsOf (C0 C1 C2 : ℕ) : TableRows :=
  ⟨rowPackOf 256 (2 ^ 255) (Nat.sub 149) (oddBallFreq 0) C0 true, 0, 0,
    rowPackOf 256 (2 ^ 255) (Nat.sub 149) (oddBallFreq 1) C1 false, 0,
    rowPackOf 256 (2 ^ 255) (Nat.sub 149) (oddBallFreq 2) C2 false⟩

/-- The rows of `-2^-σ` times the stored odd field with the data rows `rad`, `sw` at the node
`r = 32 u / v`, from the stored conversion columns `col c l'`. -/
def ballTableRows (w r sh u v M : ℕ) (col : ℕ → ℕ → ℕ) (rad sw : ℕ → ℕ) : TableRows :=
  ballTableRowsOf (ballCoefRow sh (col 0) (ballStage w r u v M rad sw 0))
    (ballCoefRow sh (col 1) (ballStage w r u v M rad sw 1))
    (ballCoefRow sh (col 2) (ballStage w r u v M rad sw 2))

/-! ### The sum of the absolute coefficients -/

/-- The sum over the 150 slots of `|coefficient| + 1` of a coefficient row, on the grid
`2^-47`. Twin of `tableAbsOf`. -/
def ballAbsOf (C : ℕ) : ℕ :=
  natSum 150 fun l ↦ Nat.sub (slot 256 l C) (2 ^ 255) + Nat.sub (2 ^ 255) (slot 256 l C) + 1

/-- The test that the three sums of a field at the node are at most `cap`. -/
def ballTableAbsOk (w r sh u v M : ℕ) (col : ℕ → ℕ → ℕ) (rad sw : ℕ → ℕ) (cap : ℕ) : Bool :=
  Nat.ble (ballAbsOf (ballCoefRow sh (col 0) (ballStage w r u v M rad sw 0))) cap &&
    Nat.ble (ballAbsOf (ballCoefRow sh (col 1) (ballStage w r u v M rad sw 1))) cap &&
    Nat.ble (ballAbsOf (ballCoefRow sh (col 2) (ballStage w r u v M rad sw 2))) cap

/-! ### The test of stored conversion columns -/

/-- The test `|(s - b) m P + G q (n - c)| ≤ m P` in natural numbers: both differences are
taken with the terms moved to the other side. -/
def nearCheck (s b n c G q m P : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul s m) P) (Nat.mul (Nat.mul G q) n))
      (Nat.add (Nat.add (Nat.mul (Nat.mul b m) P) (Nat.mul (Nat.mul G q) c)) (Nat.mul m P)) &&
    Nat.ble (Nat.add (Nat.mul (Nat.mul b m) P) (Nat.mul (Nat.mul G q) c))
      (Nat.add (Nat.add (Nat.mul (Nat.mul s m) P) (Nat.mul (Nat.mul G q) n)) (Nat.mul m P))

/-- The test of one stored integer of component `c` against the exact numerator of the
conversion number `(l, j)` over `2^600`. `s` is the biased slot of the stored integer
`K = s - slotBias massWidth` and `n` the biased slot of the numerator
`num = n - slotBias wc`. Radial: `|K 2^600 - 2^(g+10) num| ≤ 2^600`. Polar:
`|K (2l+1)(2l+2) 2^600 + 2^(g+9) (2j+1) num| ≤ (2l+1)(2l+2) 2^600`. Swirl:
`K = 2^(g+10)` for `j = l` and `K = 0` otherwise. -/
def ballConvNear (g wc c l j s n : ℕ) : Bool :=
  cond (Nat.beq c 0)
    (nearCheck s (slotBias massWidth) (slotBias wc) n (2 ^ (g + 10)) 1 1 (2 ^ (4 * 150)))
    (cond (Nat.beq c 1)
      (nearCheck s (slotBias massWidth) n (slotBias wc) (2 ^ (g + 9)) (2 * j + 1)
        ((2 * l + 1) * (2 * l + 2)) (2 ^ (4 * 150)))
      (Nat.beq s (cond (Nat.beq j l) (Nat.add (slotBias massWidth) (2 ^ (g + 10)))
        (slotBias massWidth))))

/-- The test of the stored column `X` of component `c` and spherical column `l` against the row
`N` of the exact numerators: the column has 150 slots of width `massWidth`, the absolute values
of its integers add up to at most `2^(g+10) + 150`, and every integer passes `ballConvNear`.
The integer of the mode `j` is in the slot `149 - j`. -/
def ballConvColOk (g wc c l N X : ℕ) : Bool :=
  Nat.ble (Nat.add X 1) (2 ^ (massWidth * 150)) &&
    Nat.ble
      (natSum 150 fun j ↦
        Nat.add (Nat.sub (slot massWidth (Nat.sub 149 j) X) (slotBias massWidth))
          (Nat.sub (slotBias massWidth) (slot massWidth (Nat.sub 149 j) X)))
      (Nat.add (2 ^ (g + 10)) 150) &&
    natAll 150 fun j ↦ ballConvNear g wc c l j (slot massWidth (Nat.sub 149 j) X) (slot wc j N)

/-- The integer test of stored conversion columns `col c l` against the rows `conv l` of the
exact numerators of the odd conversion over `2^(4·150)`, in signed slots of width `wc`: every
column of the three components passes `ballConvColOk`. -/
def ballConvCheck (g : ℕ) (conv : ℕ → ℕ) (wc : ℕ) (col : ℕ → ℕ → ℕ) : Bool :=
  natAll 3 fun c ↦ natAll 150 fun l ↦ ballConvColOk g wc c l (conv l) (col c l)

end NavierStokes.Nonuniqueness.Exact.OddFields
