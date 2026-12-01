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
# The rows `1136` to `1143` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1136` to `1143` add to it?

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

* `forcingRowSums1137` to `forcingRowSums1144`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1137_check` to `forcingRowSums1144_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList142`, `forcingRows_check142`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1137`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1137 : ℕ :=
  computed_nat% (forcingRowSumsAt 1137)

/-- The row of the node `1137` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1137_check : forcingRowCheckAt 1137 forcingRowSums1137 = true := by
  cega

/-- The stored value of the row of the node `1138`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1138 : ℕ :=
  computed_nat% (forcingRowSumsAt 1138)

/-- The row of the node `1138` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1138_check : forcingRowCheckAt 1138 forcingRowSums1138 = true := by
  cega

/-- The stored value of the row of the node `1139`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1139 : ℕ :=
  computed_nat% (forcingRowSumsAt 1139)

/-- The row of the node `1139` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1139_check : forcingRowCheckAt 1139 forcingRowSums1139 = true := by
  cega

/-- The stored value of the row of the node `1140`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1140 : ℕ :=
  computed_nat% (forcingRowSumsAt 1140)

/-- The row of the node `1140` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1140_check : forcingRowCheckAt 1140 forcingRowSums1140 = true := by
  cega

/-- The stored value of the row of the node `1141`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1141 : ℕ :=
  computed_nat% (forcingRowSumsAt 1141)

/-- The row of the node `1141` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1141_check : forcingRowCheckAt 1141 forcingRowSums1141 = true := by
  cega

/-- The stored value of the row of the node `1142`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1142 : ℕ :=
  computed_nat% (forcingRowSumsAt 1142)

/-- The row of the node `1142` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1142_check : forcingRowCheckAt 1142 forcingRowSums1142 = true := by
  cega

/-- The stored value of the row of the node `1143`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1143 : ℕ :=
  computed_nat% (forcingRowSumsAt 1143)

/-- The row of the node `1143` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1143_check : forcingRowCheckAt 1143 forcingRowSums1143 = true := by
  cega

/-- The stored value of the row of the node `1144`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1144 : ℕ :=
  computed_nat% (forcingRowSumsAt 1144)

/-- The row of the node `1144` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1144_check : forcingRowCheckAt 1144 forcingRowSums1144 = true := by
  cega

/-- The stored values of the rows `1136` to `1143`. -/
def forcingRowSumsList142 : List ℕ := [
  forcingRowSums1137, forcingRowSums1138, forcingRowSums1139, forcingRowSums1140,
  forcingRowSums1141, forcingRowSums1142, forcingRowSums1143, forcingRowSums1144]

/-- The rows `1136` to `1143` pass the kernel check with their stored values. -/
theorem forcingRows_check142 : ∀ r < 8,
    forcingRowCheckAt (1136 + r + 1) (forcingRowSumsList142.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1137_check
  · exact forcingRowSums1138_check
  · exact forcingRowSums1139_check
  · exact forcingRowSums1140_check
  · exact forcingRowSums1141_check
  · exact forcingRowSums1142_check
  · exact forcingRowSums1143_check
  · exact forcingRowSums1144_check

end NavierStokes.Nonuniqueness.Exact.November
