/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableCoefSums
public import NavierStokes.Nonuniqueness.Exact.Forcing.ShiftBudget
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRemainder

/-!
# Level 8's programs for its own table are cases of the programs with a layout

## Motivation

Two programs of the certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
were written with the table and the layout as arguments: the sums of the absolute values of the
coefficients of a stored table, and the single sums of the row budgets of an expansion. Level 8
has both for its own table and its own numbers. Are level 8's programs the cases of the general
ones?

## The idea

Both are. The coefficient sums agree by unfolding: level 8's window `coeffWindow` is the window
of the general program, its slot width `25` is the width of its layout, and its bias `2 ^ 24` is
`slotBias 25`. The single sums agree term by term: level 8 adds its shift `1323069` to its rate
`251250 + 3927 (m + 1)`, the general program has the base `1574319` in the rate, and the two
natural numbers are equal for every `m`, though not by unfolding.

## Main results

* `coeffAbsSumNat_eq_tableCoefAbsNat` (level 8's table, all fields and components):
  `FiniteRank.coeffAbsSumNat j k = tableCoefAbsNat levelEightLayout (intermediateTableRow k) j`,
  by `rfl`.
* `shiftWeightNat_eq_tableShiftNat` (level 8's table of row budgets, all orders):
  `FiniteRank.shiftWeightNat e = Forcing.tableShiftNat gramQTable 1574319 e`.

## Relations

`tableCoefAbsNat` (`TableCoefSums.lean`), `levelEightLayout` (`TableRowSound.lean`),
`Forcing.tableShiftNat` (`Forcing/ShiftBudget.lean`), `Forcing.rateNat`
(`Forcing/GramRemainder.lean`); level 8's `coeffAbsSumNat`, `coeffWindow`
(`Profile/FiniteRank/ExteriorProgram.lean`), `shiftWeightNat`
(`Profile/FiniteRank/IntermediateBallRemainder.lean`), `gramRateNat`, `gramQTable`, `tableSum_eq`
(`Ball/QGram/GramBudget.lean`).

## What stays open

Level 8's real statement `shiftWeight_le` is not derived from `Forcing.tableShift_le` here; it
follows from the second link and the associativity of the three rates.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (gramQTable gramRateNat tableSum tableSum_eq)
open NavierStokes.Nonuniqueness.FiniteRank (coeffAbsSumNat intermediateTableRow shiftWeightNat)
open NavierStokes.Nonuniqueness.Exact.Forcing (tableShiftNat rateNat)

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **Level 8's sums of the absolute values of the coefficients are the case of its layout.**
For every field `j` and component `k` of level 8's table, `coeffAbsSumNat j k` is
`tableCoefAbsNat` for the layout `⟨19, 25, 30⟩`, the rows of the component `k` and the field
`j`: the two programs unfold to the same loops. -/
theorem coeffAbsSumNat_eq_tableCoefAbsNat (j : Fin 19) (k : Fin 3) :
    coeffAbsSumNat j k = tableCoefAbsNat levelEightLayout (intermediateTableRow k) j :=
  rfl

/-- **Level 8's single sums of its row budgets are the case of its table and the base
`1574319`.** For every order `e`, `shiftWeightNat e` is `Forcing.tableShiftNat` for level 8's
table `gramQTable` and the base `251250 + 1323069`. The two programs add the same three numbers
in another order, so the equality is term by term and not by unfolding. -/
theorem shiftWeightNat_eq_tableShiftNat (e : ℕ) :
    shiftWeightNat e = tableShiftNat gramQTable 1574319 e := by
  unfold shiftWeightNat tableShiftNat
  rw [tableSum_eq, tableSum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : Nat.add (gramRateNat (0 + j)) 1323069 = rateNat 1574319 (0 + j) := by
    change 251250 + 3927 * (0 + j + 1) + 1323069 = 1574319 + 3927 * (0 + j + 1)
    omega
  exact congrArg (fun x ↦ Nat.mul (gramQTable.getD j 0) (Nat.pow x e)) h

end NavierStokes.Nonuniqueness.Exact.InverseResidual
