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
# The rows `1088` to `1095` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1088` to `1095` add to it?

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

* `forcingRowSums1089` to `forcingRowSums1096`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1089_check` to `forcingRowSums1096_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList136`, `forcingRows_check136`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1089`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1089 : ℕ :=
  computed_nat% (forcingRowSumsAt 1089)

/-- The row of the node `1089` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1089_check : forcingRowCheckAt 1089 forcingRowSums1089 = true := by
  cega

/-- The stored value of the row of the node `1090`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1090 : ℕ :=
  computed_nat% (forcingRowSumsAt 1090)

/-- The row of the node `1090` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1090_check : forcingRowCheckAt 1090 forcingRowSums1090 = true := by
  cega

/-- The stored value of the row of the node `1091`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1091 : ℕ :=
  computed_nat% (forcingRowSumsAt 1091)

/-- The row of the node `1091` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1091_check : forcingRowCheckAt 1091 forcingRowSums1091 = true := by
  cega

/-- The stored value of the row of the node `1092`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1092 : ℕ :=
  computed_nat% (forcingRowSumsAt 1092)

/-- The row of the node `1092` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1092_check : forcingRowCheckAt 1092 forcingRowSums1092 = true := by
  cega

/-- The stored value of the row of the node `1093`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1093 : ℕ :=
  computed_nat% (forcingRowSumsAt 1093)

/-- The row of the node `1093` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1093_check : forcingRowCheckAt 1093 forcingRowSums1093 = true := by
  cega

/-- The stored value of the row of the node `1094`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1094 : ℕ :=
  computed_nat% (forcingRowSumsAt 1094)

/-- The row of the node `1094` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1094_check : forcingRowCheckAt 1094 forcingRowSums1094 = true := by
  cega

/-- The stored value of the row of the node `1095`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1095 : ℕ :=
  computed_nat% (forcingRowSumsAt 1095)

/-- The row of the node `1095` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1095_check : forcingRowCheckAt 1095 forcingRowSums1095 = true := by
  cega

/-- The stored value of the row of the node `1096`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1096 : ℕ :=
  computed_nat% (forcingRowSumsAt 1096)

/-- The row of the node `1096` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1096_check : forcingRowCheckAt 1096 forcingRowSums1096 = true := by
  cega

/-- The stored values of the rows `1088` to `1095`. -/
def forcingRowSumsList136 : List ℕ := [
  forcingRowSums1089, forcingRowSums1090, forcingRowSums1091, forcingRowSums1092,
  forcingRowSums1093, forcingRowSums1094, forcingRowSums1095, forcingRowSums1096]

/-- The rows `1088` to `1095` pass the kernel check with their stored values. -/
theorem forcingRows_check136 : ∀ r < 8,
    forcingRowCheckAt (1088 + r + 1) (forcingRowSumsList136.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1089_check
  · exact forcingRowSums1090_check
  · exact forcingRowSums1091_check
  · exact forcingRowSums1092_check
  · exact forcingRowSums1093_check
  · exact forcingRowSums1094_check
  · exact forcingRowSums1095_check
  · exact forcingRowSums1096_check

end NavierStokes.Nonuniqueness.Exact.November
