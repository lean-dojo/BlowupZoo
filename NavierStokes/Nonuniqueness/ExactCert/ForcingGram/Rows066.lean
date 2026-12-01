/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel

/-!
# The rows `528` to `535` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `528` to `535` add to it?

## The idea

For each of these rows the matrix of the 18 forcing fields against the raw eigenfunction, divided
by `2⁵⁶` and rounded, and the trace of the matrix against column `0` of the eigenfunction are
computed once by compiled code when this module is elaborated. Nothing is trusted in that step:
the kernel evaluates the matrix itself, from the data rows of the fields, and checks that every
entry is within `2⁵⁶` of `2⁵⁶` times its stored value, that the trace is at most `2⁵⁶` times its
stored value, and that every guard of the row passes. Each row is one declaration, because the
kernel keeps every value that it computes until the end of a declaration.

## Main results

All for one example, the November data.

* `forcingRowSums0529` to `forcingRowSums0536`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0529_check` to `forcingRowSums0536_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList066`, `forcingRows_check066`: the same as a list and one statement for the
  module.

## Relations

`forcingRowCheckAt` and `forcingRowSumsAt` are those of `RowKernel.lean`, for the programs of
`Exact/Transport/NovemberPrograms.lean`. `RowSums.lean` collects the 152 modules. The twin for
the gradient form of (4.80) is `ExactCert/TrialGram/GradRows00.lean`.

## What stays open

That a passed check bounds the form of the row is `forcingRowForm_le_of_budget` (`RowFinal.lean`),
with `eigenRowsNear` (`EigenNear.lean`) for the two bridges of the eigenfunction.
Written by `Computation/Exact/generate-forcing-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored value of the row of the node `529`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0529 : ℕ :=
  computed_nat% (forcingRowSumsAt 529)

/-- The row of the node `529` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0529_check : forcingRowCheckAt 529 forcingRowSums0529 = true := by
  cega

/-- The stored value of the row of the node `530`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0530 : ℕ :=
  computed_nat% (forcingRowSumsAt 530)

/-- The row of the node `530` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0530_check : forcingRowCheckAt 530 forcingRowSums0530 = true := by
  cega

/-- The stored value of the row of the node `531`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0531 : ℕ :=
  computed_nat% (forcingRowSumsAt 531)

/-- The row of the node `531` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0531_check : forcingRowCheckAt 531 forcingRowSums0531 = true := by
  cega

/-- The stored value of the row of the node `532`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0532 : ℕ :=
  computed_nat% (forcingRowSumsAt 532)

/-- The row of the node `532` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0532_check : forcingRowCheckAt 532 forcingRowSums0532 = true := by
  cega

/-- The stored value of the row of the node `533`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0533 : ℕ :=
  computed_nat% (forcingRowSumsAt 533)

/-- The row of the node `533` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0533_check : forcingRowCheckAt 533 forcingRowSums0533 = true := by
  cega

/-- The stored value of the row of the node `534`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0534 : ℕ :=
  computed_nat% (forcingRowSumsAt 534)

/-- The row of the node `534` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0534_check : forcingRowCheckAt 534 forcingRowSums0534 = true := by
  cega

/-- The stored value of the row of the node `535`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0535 : ℕ :=
  computed_nat% (forcingRowSumsAt 535)

/-- The row of the node `535` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0535_check : forcingRowCheckAt 535 forcingRowSums0535 = true := by
  cega

/-- The stored value of the row of the node `536`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0536 : ℕ :=
  computed_nat% (forcingRowSumsAt 536)

/-- The row of the node `536` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0536_check : forcingRowCheckAt 536 forcingRowSums0536 = true := by
  cega

/-- The stored values of the rows `528` to `535`. -/
def forcingRowSumsList066 : List ℕ := [
  forcingRowSums0529, forcingRowSums0530, forcingRowSums0531, forcingRowSums0532,
  forcingRowSums0533, forcingRowSums0534, forcingRowSums0535, forcingRowSums0536]

/-- The rows `528` to `535` pass the kernel check with their stored values. -/
theorem forcingRows_check066 : ∀ r < 8,
    forcingRowCheckAt (528 + r + 1) (forcingRowSumsList066.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0529_check
  · exact forcingRowSums0530_check
  · exact forcingRowSums0531_check
  · exact forcingRowSums0532_check
  · exact forcingRowSums0533_check
  · exact forcingRowSums0534_check
  · exact forcingRowSums0535_check
  · exact forcingRowSums0536_check

end NavierStokes.Nonuniqueness.Exact.November
