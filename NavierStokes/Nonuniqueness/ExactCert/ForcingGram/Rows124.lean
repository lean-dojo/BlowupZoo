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
# The rows `992` to `999` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `992` to `999` add to it?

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

* `forcingRowSums0993` to `forcingRowSums1000`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0993_check` to `forcingRowSums1000_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList124`, `forcingRows_check124`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `993`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0993 : ℕ :=
  computed_nat% (forcingRowSumsAt 993)

/-- The row of the node `993` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0993_check : forcingRowCheckAt 993 forcingRowSums0993 = true := by
  cega

/-- The stored value of the row of the node `994`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0994 : ℕ :=
  computed_nat% (forcingRowSumsAt 994)

/-- The row of the node `994` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0994_check : forcingRowCheckAt 994 forcingRowSums0994 = true := by
  cega

/-- The stored value of the row of the node `995`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0995 : ℕ :=
  computed_nat% (forcingRowSumsAt 995)

/-- The row of the node `995` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0995_check : forcingRowCheckAt 995 forcingRowSums0995 = true := by
  cega

/-- The stored value of the row of the node `996`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0996 : ℕ :=
  computed_nat% (forcingRowSumsAt 996)

/-- The row of the node `996` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0996_check : forcingRowCheckAt 996 forcingRowSums0996 = true := by
  cega

/-- The stored value of the row of the node `997`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0997 : ℕ :=
  computed_nat% (forcingRowSumsAt 997)

/-- The row of the node `997` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0997_check : forcingRowCheckAt 997 forcingRowSums0997 = true := by
  cega

/-- The stored value of the row of the node `998`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0998 : ℕ :=
  computed_nat% (forcingRowSumsAt 998)

/-- The row of the node `998` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0998_check : forcingRowCheckAt 998 forcingRowSums0998 = true := by
  cega

/-- The stored value of the row of the node `999`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0999 : ℕ :=
  computed_nat% (forcingRowSumsAt 999)

/-- The row of the node `999` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0999_check : forcingRowCheckAt 999 forcingRowSums0999 = true := by
  cega

/-- The stored value of the row of the node `1000`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1000 : ℕ :=
  computed_nat% (forcingRowSumsAt 1000)

/-- The row of the node `1000` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1000_check : forcingRowCheckAt 1000 forcingRowSums1000 = true := by
  cega

/-- The stored values of the rows `992` to `999`. -/
def forcingRowSumsList124 : List ℕ := [
  forcingRowSums0993, forcingRowSums0994, forcingRowSums0995, forcingRowSums0996,
  forcingRowSums0997, forcingRowSums0998, forcingRowSums0999, forcingRowSums1000]

/-- The rows `992` to `999` pass the kernel check with their stored values. -/
theorem forcingRows_check124 : ∀ r < 8,
    forcingRowCheckAt (992 + r + 1) (forcingRowSumsList124.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0993_check
  · exact forcingRowSums0994_check
  · exact forcingRowSums0995_check
  · exact forcingRowSums0996_check
  · exact forcingRowSums0997_check
  · exact forcingRowSums0998_check
  · exact forcingRowSums0999_check
  · exact forcingRowSums1000_check

end NavierStokes.Nonuniqueness.Exact.November
