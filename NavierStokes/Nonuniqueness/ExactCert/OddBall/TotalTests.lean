/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BlockData
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Vectors
public import CAS.Numerics.MatrixPositivity

/-!
# The tests of the totals of the ball family

## Motivation

The total of a block of the ball family is one natural number with `930` slots of `256` bits:
the slots `2 q` and `2 q + 1` hold the two parts `R`, `S` of the value
`R / 2^168 + (π / 2) S / 2^176` of the pair with the index `q` of the `30` fields of the block.
Which tests on the five totals, programs that the kernel evaluates, say that the values are
rational, that the diagonal values are below a bound, and that the values are near the stored
centres of `G_BR` and `GR` of the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43)?

## The idea

Four tests, each a loop over indices with a comparison of natural numbers.

* The second slot of every pair is the bias, so `S = 0`.
* For a diagonal pair, `slot · vd ≤ vn · 2^168 + bias · vd`. The signed slot is
  `R = slot - bias`, so the test says `R / 2^168 ≤ vn / vd`.
* For `i, j < 25` let `R` be the first slot of the pair `(j, 25 + i mod 5)` of the block
  `⌊i / 5⌋`, `c` the entry `(i, j)` of the centre of `G_BR` in units of `2^-30`, and `K` the
  numerator of the eigenvalue `ν_i = K / 2^54`. Then
  `ν_i⁻¹ R / 2^168 - c / 2^30 = (R · 2^30 - c K · 2^114) / (K · 2^144)`, and the test
  `|R · 2^30 - c K · 2^114| · td ≤ tn · |K| · 2^144` says that the two are within `tn / td`.
* For `i ≤ j < 25` let `R` be the first slot of the pair `(i, j)` of a total and `c` the entry
  `(i, j)` of the centre of `GR`. Then `R / 2^168 - c / 2^30 = (R · 2^30 - c · 2^168) / 2^198`,
  and the test `|R · 2^30 - c · 2^168| · td ≤ tn · 2^198` says that the two are within
  `tn / td`.

## Main results

Definitions only, for all totals and all tolerances.

* `piSlotsVanish Tot`: the second slots of the `465` pairs of each of the five totals vanish.
* `diagSlotsLe n vn vd Tot`: the diagonal slots of the first `n` entries of the five totals
  are at most `vn / vd`.
* `crossSlotsNear tn td Tot`: the `625` entries `ν_i⁻¹ R / 2^168` are within `tn / td` of the
  centre of `G_BR`.
* `gramSlotsNear tn td T`: the `325` entries `R / 2^168`, `i ≤ j`, of the total `T` are within
  `tn / td` of the centre of `GR`.

## Relations

`natAll`, `slot`, `signedSlot`, `slotBias` are SymLean's, `pairIdx` is level 8's
(`Ball/QGram/NodeSound.lean`), `centerBRRows` and `centerRRows` are the stored centres
(`ExactCert/OddMatrix/BlockData.lean`) and `oddValLit` holds the numerators of the retained
odd eigenvalues (`ExactCert/Capture/Odd/Vectors.lean`). `November.oddQTotal_diag` and
`oddQTotal_center` (`ExactCert/OddQGram/Bound.lean`) are the statements of this kind for the
total of the fields `Q ψ̄_j` on the rule with `40` panels. What the tests give is proved in
`BallAssemblyChecks.lean`.

## What stays open

Nothing here: these are definitions. `Bound.lean` runs the tests on the totals of the family.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (pairIdx)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerBRRows centerRRows)
open NavierStokes.Nonuniqueness.Exact.November (oddValLit)

/-- **The second slots of all pairs vanish.** The test that for every block `g < 5` and every
pair index `k < 465` the slot `2 k + 1` of the total `Tot g` is the bias of a slot of `256`
bits: its signed value, the part of the pair that multiplies `π / 2`, is `0`. -/
def piSlotsVanish (Tot : ℕ → ℕ) : Bool :=
  natAll 5 fun g ↦ natAll 465 fun k ↦ Nat.beq (slot 256 (2 * k + 1) (Tot g)) (slotBias 256)

/-- **The diagonal slots of the first `n` entries are at most `vn / vd`.** The test that for
every block `g < 5` and every entry `a < n` the first slot of the pair `(a, a)` of the total
`Tot g` satisfies `slot · vd ≤ vn · 2^168 + bias · vd`: the signed slot `R = slot - bias`
satisfies `R / 2^168 ≤ vn / vd`. With `n = 25` it is a test of the columns, with `n = 30` of
all entries. -/
def diagSlotsLe (n vn vd : ℕ) (Tot : ℕ → ℕ) : Bool :=
  natAll 5 fun g ↦ natAll n fun a ↦
    Nat.ble (slot 256 (2 * pairIdx 30 a a) (Tot g) * vd) (vn * 2 ^ 168 + slotBias 256 * vd)

/-- **The entries of the cross matrix are within `tn / td` of the centre of `G_BR`.** The
test that for all `i, j < 25`, with `R` the first signed slot of the pair `(j, 25 + i mod 5)`
of the total `Tot ⌊i / 5⌋`, `c` the entry `(i, j)` of the stored centre of `G_BR` and `K` the
numerator of the eigenvalue `i` on the grid `2^-54`,

`|R · 2^30 - c K · 2^114| · td ≤ tn · |K| · 2^144`.

It says `|ν_i⁻¹ R / 2^168 - c / 2^30| ≤ tn / td` for `ν_i = K / 2^54`. -/
def crossSlotsNear (tn td : ℕ) (Tot : ℕ → ℕ) : Bool :=
  natAll 25 fun i ↦ natAll 25 fun j ↦
    Nat.ble
      ((signedSlot 256 (2 * pairIdx 30 j (25 + i % 5)) (Tot (i / 5)) * ((2 ^ 30 : ℕ) : ℤ) -
          (centerBRRows.getD i []).getD j 0 * signedSlot 61 i oddValLit *
            ((2 ^ 114 : ℕ) : ℤ)).natAbs * td)
      (tn * ((signedSlot 61 i oddValLit).natAbs * 2 ^ 144))

/-- **The entries of the Gram matrix of the columns are within `tn / td` of the centre of
`GR`.** The test that for all `i ≤ j < 25`, with `R` the first signed slot of the pair
`(i, j)` of the total `T` and `c` the entry `(i, j)` of the stored centre of `GR`,

`|R · 2^30 - c · 2^168| · td ≤ tn · 2^198`.

It says `|R / 2^168 - c / 2^30| ≤ tn / td`. -/
def gramSlotsNear (tn td T : ℕ) : Bool :=
  natAll 25 fun j ↦ natAll (j + 1) fun i ↦
    Nat.ble
      ((signedSlot 256 (2 * pairIdx 30 i j) T * ((2 ^ 30 : ℕ) : ℤ) -
          (centerRRows.getD i []).getD j 0 * ((2 ^ 168 : ℕ) : ℤ)).natAbs * td)
      (tn * 2 ^ 198)

end NavierStokes.Nonuniqueness.Exact.OddBall
