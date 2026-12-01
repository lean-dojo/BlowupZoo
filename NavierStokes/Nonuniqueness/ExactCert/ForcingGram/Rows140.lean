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
# The rows `1120` to `1127` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1120` to `1127` add to it?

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

* `forcingRowSums1121` to `forcingRowSums1128`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1121_check` to `forcingRowSums1128_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList140`, `forcingRows_check140`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1121`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1121 : ℕ :=
  computed_nat% (forcingRowSumsAt 1121)

/-- The row of the node `1121` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1121_check : forcingRowCheckAt 1121 forcingRowSums1121 = true := by
  cega

/-- The stored value of the row of the node `1122`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1122 : ℕ :=
  computed_nat% (forcingRowSumsAt 1122)

/-- The row of the node `1122` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1122_check : forcingRowCheckAt 1122 forcingRowSums1122 = true := by
  cega

/-- The stored value of the row of the node `1123`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1123 : ℕ :=
  computed_nat% (forcingRowSumsAt 1123)

/-- The row of the node `1123` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1123_check : forcingRowCheckAt 1123 forcingRowSums1123 = true := by
  cega

/-- The stored value of the row of the node `1124`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1124 : ℕ :=
  computed_nat% (forcingRowSumsAt 1124)

/-- The row of the node `1124` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1124_check : forcingRowCheckAt 1124 forcingRowSums1124 = true := by
  cega

/-- The stored value of the row of the node `1125`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1125 : ℕ :=
  computed_nat% (forcingRowSumsAt 1125)

/-- The row of the node `1125` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1125_check : forcingRowCheckAt 1125 forcingRowSums1125 = true := by
  cega

/-- The stored value of the row of the node `1126`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1126 : ℕ :=
  computed_nat% (forcingRowSumsAt 1126)

/-- The row of the node `1126` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1126_check : forcingRowCheckAt 1126 forcingRowSums1126 = true := by
  cega

/-- The stored value of the row of the node `1127`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1127 : ℕ :=
  computed_nat% (forcingRowSumsAt 1127)

/-- The row of the node `1127` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1127_check : forcingRowCheckAt 1127 forcingRowSums1127 = true := by
  cega

/-- The stored value of the row of the node `1128`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1128 : ℕ :=
  computed_nat% (forcingRowSumsAt 1128)

/-- The row of the node `1128` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1128_check : forcingRowCheckAt 1128 forcingRowSums1128 = true := by
  cega

/-- The stored values of the rows `1120` to `1127`. -/
def forcingRowSumsList140 : List ℕ := [
  forcingRowSums1121, forcingRowSums1122, forcingRowSums1123, forcingRowSums1124,
  forcingRowSums1125, forcingRowSums1126, forcingRowSums1127, forcingRowSums1128]

/-- The rows `1120` to `1127` pass the kernel check with their stored values. -/
theorem forcingRows_check140 : ∀ r < 8,
    forcingRowCheckAt (1120 + r + 1) (forcingRowSumsList140.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1121_check
  · exact forcingRowSums1122_check
  · exact forcingRowSums1123_check
  · exact forcingRowSums1124_check
  · exact forcingRowSums1125_check
  · exact forcingRowSums1126_check
  · exact forcingRowSums1127_check
  · exact forcingRowSums1128_check

end NavierStokes.Nonuniqueness.Exact.November
