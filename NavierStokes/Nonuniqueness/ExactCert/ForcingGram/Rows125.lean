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
# The rows `1000` to `1007` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1000` to `1007` add to it?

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

* `forcingRowSums1001` to `forcingRowSums1008`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1001_check` to `forcingRowSums1008_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList125`, `forcingRows_check125`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1001`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1001 : ℕ :=
  computed_nat% (forcingRowSumsAt 1001)

/-- The row of the node `1001` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1001_check : forcingRowCheckAt 1001 forcingRowSums1001 = true := by
  cega

/-- The stored value of the row of the node `1002`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1002 : ℕ :=
  computed_nat% (forcingRowSumsAt 1002)

/-- The row of the node `1002` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1002_check : forcingRowCheckAt 1002 forcingRowSums1002 = true := by
  cega

/-- The stored value of the row of the node `1003`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1003 : ℕ :=
  computed_nat% (forcingRowSumsAt 1003)

/-- The row of the node `1003` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1003_check : forcingRowCheckAt 1003 forcingRowSums1003 = true := by
  cega

/-- The stored value of the row of the node `1004`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1004 : ℕ :=
  computed_nat% (forcingRowSumsAt 1004)

/-- The row of the node `1004` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1004_check : forcingRowCheckAt 1004 forcingRowSums1004 = true := by
  cega

/-- The stored value of the row of the node `1005`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1005 : ℕ :=
  computed_nat% (forcingRowSumsAt 1005)

/-- The row of the node `1005` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1005_check : forcingRowCheckAt 1005 forcingRowSums1005 = true := by
  cega

/-- The stored value of the row of the node `1006`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1006 : ℕ :=
  computed_nat% (forcingRowSumsAt 1006)

/-- The row of the node `1006` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1006_check : forcingRowCheckAt 1006 forcingRowSums1006 = true := by
  cega

/-- The stored value of the row of the node `1007`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1007 : ℕ :=
  computed_nat% (forcingRowSumsAt 1007)

/-- The row of the node `1007` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1007_check : forcingRowCheckAt 1007 forcingRowSums1007 = true := by
  cega

/-- The stored value of the row of the node `1008`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1008 : ℕ :=
  computed_nat% (forcingRowSumsAt 1008)

/-- The row of the node `1008` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1008_check : forcingRowCheckAt 1008 forcingRowSums1008 = true := by
  cega

/-- The stored values of the rows `1000` to `1007`. -/
def forcingRowSumsList125 : List ℕ := [
  forcingRowSums1001, forcingRowSums1002, forcingRowSums1003, forcingRowSums1004,
  forcingRowSums1005, forcingRowSums1006, forcingRowSums1007, forcingRowSums1008]

/-- The rows `1000` to `1007` pass the kernel check with their stored values. -/
theorem forcingRows_check125 : ∀ r < 8,
    forcingRowCheckAt (1000 + r + 1) (forcingRowSumsList125.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1001_check
  · exact forcingRowSums1002_check
  · exact forcingRowSums1003_check
  · exact forcingRowSums1004_check
  · exact forcingRowSums1005_check
  · exact forcingRowSums1006_check
  · exact forcingRowSums1007_check
  · exact forcingRowSums1008_check

end NavierStokes.Nonuniqueness.Exact.November
