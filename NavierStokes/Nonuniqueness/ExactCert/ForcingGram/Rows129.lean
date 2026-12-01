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
# The rows `1032` to `1039` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1032` to `1039` add to it?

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

* `forcingRowSums1033` to `forcingRowSums1040`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1033_check` to `forcingRowSums1040_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList129`, `forcingRows_check129`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1033`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1033 : ℕ :=
  computed_nat% (forcingRowSumsAt 1033)

/-- The row of the node `1033` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1033_check : forcingRowCheckAt 1033 forcingRowSums1033 = true := by
  cega

/-- The stored value of the row of the node `1034`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1034 : ℕ :=
  computed_nat% (forcingRowSumsAt 1034)

/-- The row of the node `1034` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1034_check : forcingRowCheckAt 1034 forcingRowSums1034 = true := by
  cega

/-- The stored value of the row of the node `1035`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1035 : ℕ :=
  computed_nat% (forcingRowSumsAt 1035)

/-- The row of the node `1035` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1035_check : forcingRowCheckAt 1035 forcingRowSums1035 = true := by
  cega

/-- The stored value of the row of the node `1036`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1036 : ℕ :=
  computed_nat% (forcingRowSumsAt 1036)

/-- The row of the node `1036` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1036_check : forcingRowCheckAt 1036 forcingRowSums1036 = true := by
  cega

/-- The stored value of the row of the node `1037`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1037 : ℕ :=
  computed_nat% (forcingRowSumsAt 1037)

/-- The row of the node `1037` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1037_check : forcingRowCheckAt 1037 forcingRowSums1037 = true := by
  cega

/-- The stored value of the row of the node `1038`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1038 : ℕ :=
  computed_nat% (forcingRowSumsAt 1038)

/-- The row of the node `1038` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1038_check : forcingRowCheckAt 1038 forcingRowSums1038 = true := by
  cega

/-- The stored value of the row of the node `1039`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1039 : ℕ :=
  computed_nat% (forcingRowSumsAt 1039)

/-- The row of the node `1039` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1039_check : forcingRowCheckAt 1039 forcingRowSums1039 = true := by
  cega

/-- The stored value of the row of the node `1040`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1040 : ℕ :=
  computed_nat% (forcingRowSumsAt 1040)

/-- The row of the node `1040` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1040_check : forcingRowCheckAt 1040 forcingRowSums1040 = true := by
  cega

/-- The stored values of the rows `1032` to `1039`. -/
def forcingRowSumsList129 : List ℕ := [
  forcingRowSums1033, forcingRowSums1034, forcingRowSums1035, forcingRowSums1036,
  forcingRowSums1037, forcingRowSums1038, forcingRowSums1039, forcingRowSums1040]

/-- The rows `1032` to `1039` pass the kernel check with their stored values. -/
theorem forcingRows_check129 : ∀ r < 8,
    forcingRowCheckAt (1032 + r + 1) (forcingRowSumsList129.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1033_check
  · exact forcingRowSums1034_check
  · exact forcingRowSums1035_check
  · exact forcingRowSums1036_check
  · exact forcingRowSums1037_check
  · exact forcingRowSums1038_check
  · exact forcingRowSums1039_check
  · exact forcingRowSums1040_check

end NavierStokes.Nonuniqueness.Exact.November
