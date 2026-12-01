/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableModel

/-!
# The coefficients of the forcing rows

## Motivation

The programs of `Forcing/Programs.lean` work on packed integers. Which integer sits in each slot
of the rows they form, as a function of the coefficients of the entry rows, the field rows and
the table rows?

## The idea

A packed row is a list of integer coefficients, one per frequency, and a product of two packed
rows holds the convolution of the two lists. So the part of type `τ` of component `i` of
`∑_I P_iI ψ_I` has in slot `x` the sum, over the `I` whose product has type `τ`, of the signed
convolution of the entry row `(i, I)` with the field row `I` (`forcingCoeff`). The row `w_{iτ}`
has in slot `x` this number minus `⌊√(2π) 2 ^ 60⌋` times the table coefficient, rounded by `52`
bits (`rowCoeff`). The types of the six entries are the argument `isSin`, as in the programs.

## Main results

Definitions only (scope: all type assignments `isSin` and all coefficient functions).

* `forcingCoeff isSin Qc pc i τ x`: the coefficients of `forcingPart`.
* `rowCoeff isSin Qc pc tc i τ x`: the coefficients of `forcingRow`.
* `forcingCoeff_entryIsSin`, `rowCoeff_entryIsSin`: for `isSin = entryIsSin` they are level 8's
  `qPartCoeff` and `wCoeff`.

## Relations

`zSign`, `zConv`, `zShift`, `tableShift`, `sqrtTwoPiFixed` and the coefficients of the later
stages (`tgCoeff`, `tdCoeff`, `tablePairRat`, `tablePairPi`, which take arbitrary rows) are
level 8's and SymLean's (`NavierStokes/Nonuniqueness/Ball/QGram/TableModel.lean`,
`TableKernel.lean`, `KernelStages.lean`, `CAS/Numerics/PackedSignedRows.lean`).
`Forcing/NodeSound.lean` proves that the programs compute these coefficients.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- The coefficients of the part of type `τ` of component `i` of `∑_I P_iI ψ_I` for entry rows
of the types `isSin` (`799` slots, grid `2 ^ (-108)`): the sum over the `I` whose product has
type `τ` of the signed convolutions of the entry coefficients `Qc` with the field coefficients
`pc`. -/
def forcingCoeff (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3)
    (τ : Bool) (x : ℕ) : ℤ :=
  ∑ I : Fin 3, if (isSin (compensationSlot i I) != compIsSin I) = τ then
    zSign (isSin (compensationSlot i I)) (compIsSin I) *
      zConv 601 199 (Qc (compensationSlot i I)) (pc I) x
  else 0

/-- The coefficients of the row `w_{iτ}` (`799` slots, grid `2 ^ (-56)`): `forcingCoeff` minus
`⌊√(2π) 2 ^ 60⌋` times the table coefficient at the same frequency, rounded by `52` bits, and `0`
past slot `798`. -/
def rowCoeff (isSin : Fin 6 → Bool) (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ)
    (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  if x < 799 then
    zShift 52 (forcingCoeff isSin Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x)
  else 0

/-! ### Level 8 is the case of its own types -/

/-- Level 8's `qPartCoeff` is `forcingCoeff` for the types `entryIsSin` of the March `Q`. -/
theorem forcingCoeff_entryIsSin : forcingCoeff entryIsSin = qPartCoeff := rfl

/-- Level 8's `wCoeff` is `rowCoeff` for the types `entryIsSin`. -/
theorem rowCoeff_entryIsSin : rowCoeff entryIsSin = wCoeff := rfl

end NavierStokes.Nonuniqueness.Exact.Forcing
