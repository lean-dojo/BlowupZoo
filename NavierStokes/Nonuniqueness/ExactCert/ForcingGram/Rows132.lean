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
# The rows `1056` to `1063` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1056` to `1063` add to it?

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

* `forcingRowSums1057` to `forcingRowSums1064`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1057_check` to `forcingRowSums1064_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList132`, `forcingRows_check132`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1057`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1057 : ℕ :=
  computed_nat% (forcingRowSumsAt 1057)

/-- The row of the node `1057` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1057_check : forcingRowCheckAt 1057 forcingRowSums1057 = true := by
  cega

/-- The stored value of the row of the node `1058`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1058 : ℕ :=
  computed_nat% (forcingRowSumsAt 1058)

/-- The row of the node `1058` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1058_check : forcingRowCheckAt 1058 forcingRowSums1058 = true := by
  cega

/-- The stored value of the row of the node `1059`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1059 : ℕ :=
  computed_nat% (forcingRowSumsAt 1059)

/-- The row of the node `1059` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1059_check : forcingRowCheckAt 1059 forcingRowSums1059 = true := by
  cega

/-- The stored value of the row of the node `1060`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1060 : ℕ :=
  computed_nat% (forcingRowSumsAt 1060)

/-- The row of the node `1060` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1060_check : forcingRowCheckAt 1060 forcingRowSums1060 = true := by
  cega

/-- The stored value of the row of the node `1061`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1061 : ℕ :=
  computed_nat% (forcingRowSumsAt 1061)

/-- The row of the node `1061` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1061_check : forcingRowCheckAt 1061 forcingRowSums1061 = true := by
  cega

/-- The stored value of the row of the node `1062`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1062 : ℕ :=
  computed_nat% (forcingRowSumsAt 1062)

/-- The row of the node `1062` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1062_check : forcingRowCheckAt 1062 forcingRowSums1062 = true := by
  cega

/-- The stored value of the row of the node `1063`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1063 : ℕ :=
  computed_nat% (forcingRowSumsAt 1063)

/-- The row of the node `1063` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1063_check : forcingRowCheckAt 1063 forcingRowSums1063 = true := by
  cega

/-- The stored value of the row of the node `1064`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1064 : ℕ :=
  computed_nat% (forcingRowSumsAt 1064)

/-- The row of the node `1064` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1064_check : forcingRowCheckAt 1064 forcingRowSums1064 = true := by
  cega

/-- The stored values of the rows `1056` to `1063`. -/
def forcingRowSumsList132 : List ℕ := [
  forcingRowSums1057, forcingRowSums1058, forcingRowSums1059, forcingRowSums1060,
  forcingRowSums1061, forcingRowSums1062, forcingRowSums1063, forcingRowSums1064]

/-- The rows `1056` to `1063` pass the kernel check with their stored values. -/
theorem forcingRows_check132 : ∀ r < 8,
    forcingRowCheckAt (1056 + r + 1) (forcingRowSumsList132.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1057_check
  · exact forcingRowSums1058_check
  · exact forcingRowSums1059_check
  · exact forcingRowSums1060_check
  · exact forcingRowSums1061_check
  · exact forcingRowSums1062_check
  · exact forcingRowSums1063_check
  · exact forcingRowSums1064_check

end NavierStokes.Nonuniqueness.Exact.November
