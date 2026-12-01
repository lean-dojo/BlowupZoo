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
# The rows `1040` to `1047` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1040` to `1047` add to it?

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

* `forcingRowSums1041` to `forcingRowSums1048`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1041_check` to `forcingRowSums1048_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList130`, `forcingRows_check130`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1041`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1041 : ℕ :=
  computed_nat% (forcingRowSumsAt 1041)

/-- The row of the node `1041` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1041_check : forcingRowCheckAt 1041 forcingRowSums1041 = true := by
  cega

/-- The stored value of the row of the node `1042`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1042 : ℕ :=
  computed_nat% (forcingRowSumsAt 1042)

/-- The row of the node `1042` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1042_check : forcingRowCheckAt 1042 forcingRowSums1042 = true := by
  cega

/-- The stored value of the row of the node `1043`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1043 : ℕ :=
  computed_nat% (forcingRowSumsAt 1043)

/-- The row of the node `1043` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1043_check : forcingRowCheckAt 1043 forcingRowSums1043 = true := by
  cega

/-- The stored value of the row of the node `1044`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1044 : ℕ :=
  computed_nat% (forcingRowSumsAt 1044)

/-- The row of the node `1044` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1044_check : forcingRowCheckAt 1044 forcingRowSums1044 = true := by
  cega

/-- The stored value of the row of the node `1045`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1045 : ℕ :=
  computed_nat% (forcingRowSumsAt 1045)

/-- The row of the node `1045` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1045_check : forcingRowCheckAt 1045 forcingRowSums1045 = true := by
  cega

/-- The stored value of the row of the node `1046`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1046 : ℕ :=
  computed_nat% (forcingRowSumsAt 1046)

/-- The row of the node `1046` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1046_check : forcingRowCheckAt 1046 forcingRowSums1046 = true := by
  cega

/-- The stored value of the row of the node `1047`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1047 : ℕ :=
  computed_nat% (forcingRowSumsAt 1047)

/-- The row of the node `1047` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1047_check : forcingRowCheckAt 1047 forcingRowSums1047 = true := by
  cega

/-- The stored value of the row of the node `1048`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1048 : ℕ :=
  computed_nat% (forcingRowSumsAt 1048)

/-- The row of the node `1048` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1048_check : forcingRowCheckAt 1048 forcingRowSums1048 = true := by
  cega

/-- The stored values of the rows `1040` to `1047`. -/
def forcingRowSumsList130 : List ℕ := [
  forcingRowSums1041, forcingRowSums1042, forcingRowSums1043, forcingRowSums1044,
  forcingRowSums1045, forcingRowSums1046, forcingRowSums1047, forcingRowSums1048]

/-- The rows `1040` to `1047` pass the kernel check with their stored values. -/
theorem forcingRows_check130 : ∀ r < 8,
    forcingRowCheckAt (1040 + r + 1) (forcingRowSumsList130.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1041_check
  · exact forcingRowSums1042_check
  · exact forcingRowSums1043_check
  · exact forcingRowSums1044_check
  · exact forcingRowSums1045_check
  · exact forcingRowSums1046_check
  · exact forcingRowSums1047_check
  · exact forcingRowSums1048_check

end NavierStokes.Nonuniqueness.Exact.November
