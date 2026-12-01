/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowSums
public import NavierStokes.Nonuniqueness.Exact.Transport.ForcingUpper
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowSums
public meta import NavierStokes.Nonuniqueness.Exact.Transport.ForcingUpper

/-!
# The weighted totals of the 1,211 rows of the Gram matrix of the fields `F_j^U`

## Motivation

The integer upper matrix of the form of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is read from four kinds of sums over the 1,211 rows of the period
rule (`Exact/Transport/ForcingUpper.lean`): the sums of the integer weights, the weighted sums
of the 324 slots of the stored matrices, and the weighted sum of the trace slots. Which numbers
are they for the stored rows and the stored weights?

## The idea

The sums are computed by compiled code when this module is elaborated. Nothing is trusted in
that step: the kernel evaluates the same sums and compares. The 324 weighted sums of the matrix
slots are kept in one number with slots of 256 bits, and the kernel compares slot by slot, so
no bound of the sums is needed.

## Main results

All for one example, the November data.

* `forcingTotals`, `weightedSlotSum_forcing`: for every slot `k < 324` the sum over the rows of
  `forcingWeightA j` times the slot `k` of `forcingRowValue j` is the slot `k` of width `256`
  of `forcingTotals`.
* `forcingWeightSumA`, `natSum_forcingWeightA`, `forcingWeightSumB`, `natSum_forcingWeightB`:
  the sums of the two integer weights over the rows.
* `forcingTraceTotal`, `weightedSlotSum_forcingTrace`: the sum over the rows of
  `forcingWeightB j` times the trace slot `324`.

## Relations

`weightedSlotSum` (`Exact/Transport/ForcingUpper.lean`); `forcingRowValue` (`RowSums.lean`);
`forcingWeightA`, `forcingWeightB` (`WeightSums.lean`). They are the hypotheses `hG`, `hsA`,
`hsB`, `htr` of `November.even_forcing_le_of_rows`. The twin for the row weights of (4.80) is
`ExactCert/TrialGram/GradWeightSums.lean`.

## What stays open

Nothing for the sums. (4.83) is not proved here: `Bound.lean` and `Final.lean` reduce it to two
statements about the stored eigenfunction, the lower bound `0.999` of its mass and
`EigenRowsNear` (`EigenParts.lean`). Both are theorems (`forcingMass_le_integral`,
`EvenForcingBound.lean`; `eigenRowsNear`, `EigenNear.lean`), and (4.83) is `even_forcing_le`
(`EvenForcingBound.lean`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The weighted sums of the 324 matrix slots of the stored rows, with the weights
`forcingWeightA`, in slots of 256 bits. Computed during elaboration. -/
def forcingTotals : ℕ :=
  computed_nat% (packSlots 256 324 (weightedSlotSum 1211 forcingWeightA forcingRowValue))

/-- The kernel evaluates the 324 weighted sums of the matrix slots and finds the stored slots. -/
theorem forcingTotals_check :
    natAll 324 (fun k ↦ Nat.beq (weightedSlotSum 1211 forcingWeightA forcingRowValue k)
      (slot 256 k forcingTotals)) = true := by
  cega

/-- **The weighted sum of the slot `k` of the stored rows is the slot `k` of
`forcingTotals`**, for every matrix slot `k < 324`. -/
theorem weightedSlotSum_forcing {k : ℕ} (hk : k < 324) :
    weightedSlotSum 1211 forcingWeightA forcingRowValue k = slot 256 k forcingTotals :=
  Nat.eq_of_beq_eq_true (natAll_spec forcingTotals_check hk)

/-- The sum of the integer weights `forcingWeightA` of the 1,211 rows. Computed during
elaboration. -/
def forcingWeightSumA : ℕ := computed_nat% (natSum 1211 forcingWeightA)

/-- The kernel evaluates the sum of the weights `forcingWeightA` and finds the stored number. -/
theorem natSum_forcingWeightA : natSum 1211 forcingWeightA = forcingWeightSumA := by
  cega

/-- The sum of the integer weights `forcingWeightB` of the 1,211 rows. Computed during
elaboration. -/
def forcingWeightSumB : ℕ := computed_nat% (natSum 1211 forcingWeightB)

/-- The kernel evaluates the sum of the weights `forcingWeightB` and finds the stored number. -/
theorem natSum_forcingWeightB : natSum 1211 forcingWeightB = forcingWeightSumB := by
  cega

/-- The sum over the rows of `forcingWeightB` times the trace slot `324` of the stored row.
Computed during elaboration. -/
def forcingTraceTotal : ℕ :=
  computed_nat% (weightedSlotSum 1211 forcingWeightB forcingRowValue 324)

/-- The kernel evaluates the weighted sum of the trace slots and finds the stored number. -/
theorem weightedSlotSum_forcingTrace :
    weightedSlotSum 1211 forcingWeightB forcingRowValue 324 = forcingTraceTotal := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
