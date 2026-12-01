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
# The rows `1072` to `1079` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1072` to `1079` add to it?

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

* `forcingRowSums1073` to `forcingRowSums1080`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1073_check` to `forcingRowSums1080_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList134`, `forcingRows_check134`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1073`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1073 : ℕ :=
  computed_nat% (forcingRowSumsAt 1073)

/-- The row of the node `1073` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1073_check : forcingRowCheckAt 1073 forcingRowSums1073 = true := by
  cega

/-- The stored value of the row of the node `1074`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1074 : ℕ :=
  computed_nat% (forcingRowSumsAt 1074)

/-- The row of the node `1074` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1074_check : forcingRowCheckAt 1074 forcingRowSums1074 = true := by
  cega

/-- The stored value of the row of the node `1075`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1075 : ℕ :=
  computed_nat% (forcingRowSumsAt 1075)

/-- The row of the node `1075` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1075_check : forcingRowCheckAt 1075 forcingRowSums1075 = true := by
  cega

/-- The stored value of the row of the node `1076`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1076 : ℕ :=
  computed_nat% (forcingRowSumsAt 1076)

/-- The row of the node `1076` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1076_check : forcingRowCheckAt 1076 forcingRowSums1076 = true := by
  cega

/-- The stored value of the row of the node `1077`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1077 : ℕ :=
  computed_nat% (forcingRowSumsAt 1077)

/-- The row of the node `1077` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1077_check : forcingRowCheckAt 1077 forcingRowSums1077 = true := by
  cega

/-- The stored value of the row of the node `1078`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1078 : ℕ :=
  computed_nat% (forcingRowSumsAt 1078)

/-- The row of the node `1078` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1078_check : forcingRowCheckAt 1078 forcingRowSums1078 = true := by
  cega

/-- The stored value of the row of the node `1079`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1079 : ℕ :=
  computed_nat% (forcingRowSumsAt 1079)

/-- The row of the node `1079` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1079_check : forcingRowCheckAt 1079 forcingRowSums1079 = true := by
  cega

/-- The stored value of the row of the node `1080`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1080 : ℕ :=
  computed_nat% (forcingRowSumsAt 1080)

/-- The row of the node `1080` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1080_check : forcingRowCheckAt 1080 forcingRowSums1080 = true := by
  cega

/-- The stored values of the rows `1072` to `1079`. -/
def forcingRowSumsList134 : List ℕ := [
  forcingRowSums1073, forcingRowSums1074, forcingRowSums1075, forcingRowSums1076,
  forcingRowSums1077, forcingRowSums1078, forcingRowSums1079, forcingRowSums1080]

/-- The rows `1072` to `1079` pass the kernel check with their stored values. -/
theorem forcingRows_check134 : ∀ r < 8,
    forcingRowCheckAt (1072 + r + 1) (forcingRowSumsList134.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1073_check
  · exact forcingRowSums1074_check
  · exact forcingRowSums1075_check
  · exact forcingRowSums1076_check
  · exact forcingRowSums1077_check
  · exact forcingRowSums1078_check
  · exact forcingRowSums1079_check
  · exact forcingRowSums1080_check

end NavierStokes.Nonuniqueness.Exact.November
