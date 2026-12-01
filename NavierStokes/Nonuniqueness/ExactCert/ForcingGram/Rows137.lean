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
# The rows `1096` to `1103` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1096` to `1103` add to it?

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

* `forcingRowSums1097` to `forcingRowSums1104`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1097_check` to `forcingRowSums1104_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList137`, `forcingRows_check137`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1097`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1097 : ℕ :=
  computed_nat% (forcingRowSumsAt 1097)

/-- The row of the node `1097` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1097_check : forcingRowCheckAt 1097 forcingRowSums1097 = true := by
  cega

/-- The stored value of the row of the node `1098`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1098 : ℕ :=
  computed_nat% (forcingRowSumsAt 1098)

/-- The row of the node `1098` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1098_check : forcingRowCheckAt 1098 forcingRowSums1098 = true := by
  cega

/-- The stored value of the row of the node `1099`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1099 : ℕ :=
  computed_nat% (forcingRowSumsAt 1099)

/-- The row of the node `1099` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1099_check : forcingRowCheckAt 1099 forcingRowSums1099 = true := by
  cega

/-- The stored value of the row of the node `1100`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1100 : ℕ :=
  computed_nat% (forcingRowSumsAt 1100)

/-- The row of the node `1100` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1100_check : forcingRowCheckAt 1100 forcingRowSums1100 = true := by
  cega

/-- The stored value of the row of the node `1101`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1101 : ℕ :=
  computed_nat% (forcingRowSumsAt 1101)

/-- The row of the node `1101` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1101_check : forcingRowCheckAt 1101 forcingRowSums1101 = true := by
  cega

/-- The stored value of the row of the node `1102`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1102 : ℕ :=
  computed_nat% (forcingRowSumsAt 1102)

/-- The row of the node `1102` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1102_check : forcingRowCheckAt 1102 forcingRowSums1102 = true := by
  cega

/-- The stored value of the row of the node `1103`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1103 : ℕ :=
  computed_nat% (forcingRowSumsAt 1103)

/-- The row of the node `1103` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1103_check : forcingRowCheckAt 1103 forcingRowSums1103 = true := by
  cega

/-- The stored value of the row of the node `1104`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1104 : ℕ :=
  computed_nat% (forcingRowSumsAt 1104)

/-- The row of the node `1104` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1104_check : forcingRowCheckAt 1104 forcingRowSums1104 = true := by
  cega

/-- The stored values of the rows `1096` to `1103`. -/
def forcingRowSumsList137 : List ℕ := [
  forcingRowSums1097, forcingRowSums1098, forcingRowSums1099, forcingRowSums1100,
  forcingRowSums1101, forcingRowSums1102, forcingRowSums1103, forcingRowSums1104]

/-- The rows `1096` to `1103` pass the kernel check with their stored values. -/
theorem forcingRows_check137 : ∀ r < 8,
    forcingRowCheckAt (1096 + r + 1) (forcingRowSumsList137.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1097_check
  · exact forcingRowSums1098_check
  · exact forcingRowSums1099_check
  · exact forcingRowSums1100_check
  · exact forcingRowSums1101_check
  · exact forcingRowSums1102_check
  · exact forcingRowSums1103_check
  · exact forcingRowSums1104_check

end NavierStokes.Nonuniqueness.Exact.November
