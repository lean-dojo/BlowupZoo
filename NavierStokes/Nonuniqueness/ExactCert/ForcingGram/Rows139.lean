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
# The rows `1112` to `1119` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1112` to `1119` add to it?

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

* `forcingRowSums1113` to `forcingRowSums1120`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1113_check` to `forcingRowSums1120_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList139`, `forcingRows_check139`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1113`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1113 : ℕ :=
  computed_nat% (forcingRowSumsAt 1113)

/-- The row of the node `1113` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1113_check : forcingRowCheckAt 1113 forcingRowSums1113 = true := by
  cega

/-- The stored value of the row of the node `1114`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1114 : ℕ :=
  computed_nat% (forcingRowSumsAt 1114)

/-- The row of the node `1114` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1114_check : forcingRowCheckAt 1114 forcingRowSums1114 = true := by
  cega

/-- The stored value of the row of the node `1115`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1115 : ℕ :=
  computed_nat% (forcingRowSumsAt 1115)

/-- The row of the node `1115` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1115_check : forcingRowCheckAt 1115 forcingRowSums1115 = true := by
  cega

/-- The stored value of the row of the node `1116`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1116 : ℕ :=
  computed_nat% (forcingRowSumsAt 1116)

/-- The row of the node `1116` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1116_check : forcingRowCheckAt 1116 forcingRowSums1116 = true := by
  cega

/-- The stored value of the row of the node `1117`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1117 : ℕ :=
  computed_nat% (forcingRowSumsAt 1117)

/-- The row of the node `1117` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1117_check : forcingRowCheckAt 1117 forcingRowSums1117 = true := by
  cega

/-- The stored value of the row of the node `1118`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1118 : ℕ :=
  computed_nat% (forcingRowSumsAt 1118)

/-- The row of the node `1118` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1118_check : forcingRowCheckAt 1118 forcingRowSums1118 = true := by
  cega

/-- The stored value of the row of the node `1119`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1119 : ℕ :=
  computed_nat% (forcingRowSumsAt 1119)

/-- The row of the node `1119` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1119_check : forcingRowCheckAt 1119 forcingRowSums1119 = true := by
  cega

/-- The stored value of the row of the node `1120`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1120 : ℕ :=
  computed_nat% (forcingRowSumsAt 1120)

/-- The row of the node `1120` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1120_check : forcingRowCheckAt 1120 forcingRowSums1120 = true := by
  cega

/-- The stored values of the rows `1112` to `1119`. -/
def forcingRowSumsList139 : List ℕ := [
  forcingRowSums1113, forcingRowSums1114, forcingRowSums1115, forcingRowSums1116,
  forcingRowSums1117, forcingRowSums1118, forcingRowSums1119, forcingRowSums1120]

/-- The rows `1112` to `1119` pass the kernel check with their stored values. -/
theorem forcingRows_check139 : ∀ r < 8,
    forcingRowCheckAt (1112 + r + 1) (forcingRowSumsList139.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1113_check
  · exact forcingRowSums1114_check
  · exact forcingRowSums1115_check
  · exact forcingRowSums1116_check
  · exact forcingRowSums1117_check
  · exact forcingRowSums1118_check
  · exact forcingRowSums1119_check
  · exact forcingRowSums1120_check

end NavierStokes.Nonuniqueness.Exact.November
