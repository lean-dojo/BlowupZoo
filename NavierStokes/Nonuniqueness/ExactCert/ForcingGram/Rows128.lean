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
# The rows `1024` to `1031` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1024` to `1031` add to it?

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

* `forcingRowSums1025` to `forcingRowSums1032`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1025_check` to `forcingRowSums1032_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList128`, `forcingRows_check128`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1025`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1025 : ℕ :=
  computed_nat% (forcingRowSumsAt 1025)

/-- The row of the node `1025` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1025_check : forcingRowCheckAt 1025 forcingRowSums1025 = true := by
  cega

/-- The stored value of the row of the node `1026`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1026 : ℕ :=
  computed_nat% (forcingRowSumsAt 1026)

/-- The row of the node `1026` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1026_check : forcingRowCheckAt 1026 forcingRowSums1026 = true := by
  cega

/-- The stored value of the row of the node `1027`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1027 : ℕ :=
  computed_nat% (forcingRowSumsAt 1027)

/-- The row of the node `1027` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1027_check : forcingRowCheckAt 1027 forcingRowSums1027 = true := by
  cega

/-- The stored value of the row of the node `1028`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1028 : ℕ :=
  computed_nat% (forcingRowSumsAt 1028)

/-- The row of the node `1028` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1028_check : forcingRowCheckAt 1028 forcingRowSums1028 = true := by
  cega

/-- The stored value of the row of the node `1029`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1029 : ℕ :=
  computed_nat% (forcingRowSumsAt 1029)

/-- The row of the node `1029` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1029_check : forcingRowCheckAt 1029 forcingRowSums1029 = true := by
  cega

/-- The stored value of the row of the node `1030`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1030 : ℕ :=
  computed_nat% (forcingRowSumsAt 1030)

/-- The row of the node `1030` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1030_check : forcingRowCheckAt 1030 forcingRowSums1030 = true := by
  cega

/-- The stored value of the row of the node `1031`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1031 : ℕ :=
  computed_nat% (forcingRowSumsAt 1031)

/-- The row of the node `1031` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1031_check : forcingRowCheckAt 1031 forcingRowSums1031 = true := by
  cega

/-- The stored value of the row of the node `1032`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1032 : ℕ :=
  computed_nat% (forcingRowSumsAt 1032)

/-- The row of the node `1032` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1032_check : forcingRowCheckAt 1032 forcingRowSums1032 = true := by
  cega

/-- The stored values of the rows `1024` to `1031`. -/
def forcingRowSumsList128 : List ℕ := [
  forcingRowSums1025, forcingRowSums1026, forcingRowSums1027, forcingRowSums1028,
  forcingRowSums1029, forcingRowSums1030, forcingRowSums1031, forcingRowSums1032]

/-- The rows `1024` to `1031` pass the kernel check with their stored values. -/
theorem forcingRows_check128 : ∀ r < 8,
    forcingRowCheckAt (1024 + r + 1) (forcingRowSumsList128.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1025_check
  · exact forcingRowSums1026_check
  · exact forcingRowSums1027_check
  · exact forcingRowSums1028_check
  · exact forcingRowSums1029_check
  · exact forcingRowSums1030_check
  · exact forcingRowSums1031_check
  · exact forcingRowSums1032_check

end NavierStokes.Nonuniqueness.Exact.November
