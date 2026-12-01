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
# The rows `1144` to `1151` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1144` to `1151` add to it?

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

* `forcingRowSums1145` to `forcingRowSums1152`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1145_check` to `forcingRowSums1152_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList143`, `forcingRows_check143`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1145`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1145 : ℕ :=
  computed_nat% (forcingRowSumsAt 1145)

/-- The row of the node `1145` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1145_check : forcingRowCheckAt 1145 forcingRowSums1145 = true := by
  cega

/-- The stored value of the row of the node `1146`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1146 : ℕ :=
  computed_nat% (forcingRowSumsAt 1146)

/-- The row of the node `1146` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1146_check : forcingRowCheckAt 1146 forcingRowSums1146 = true := by
  cega

/-- The stored value of the row of the node `1147`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1147 : ℕ :=
  computed_nat% (forcingRowSumsAt 1147)

/-- The row of the node `1147` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1147_check : forcingRowCheckAt 1147 forcingRowSums1147 = true := by
  cega

/-- The stored value of the row of the node `1148`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1148 : ℕ :=
  computed_nat% (forcingRowSumsAt 1148)

/-- The row of the node `1148` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1148_check : forcingRowCheckAt 1148 forcingRowSums1148 = true := by
  cega

/-- The stored value of the row of the node `1149`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1149 : ℕ :=
  computed_nat% (forcingRowSumsAt 1149)

/-- The row of the node `1149` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1149_check : forcingRowCheckAt 1149 forcingRowSums1149 = true := by
  cega

/-- The stored value of the row of the node `1150`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1150 : ℕ :=
  computed_nat% (forcingRowSumsAt 1150)

/-- The row of the node `1150` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1150_check : forcingRowCheckAt 1150 forcingRowSums1150 = true := by
  cega

/-- The stored value of the row of the node `1151`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1151 : ℕ :=
  computed_nat% (forcingRowSumsAt 1151)

/-- The row of the node `1151` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1151_check : forcingRowCheckAt 1151 forcingRowSums1151 = true := by
  cega

/-- The stored value of the row of the node `1152`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1152 : ℕ :=
  computed_nat% (forcingRowSumsAt 1152)

/-- The row of the node `1152` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1152_check : forcingRowCheckAt 1152 forcingRowSums1152 = true := by
  cega

/-- The stored values of the rows `1144` to `1151`. -/
def forcingRowSumsList143 : List ℕ := [
  forcingRowSums1145, forcingRowSums1146, forcingRowSums1147, forcingRowSums1148,
  forcingRowSums1149, forcingRowSums1150, forcingRowSums1151, forcingRowSums1152]

/-- The rows `1144` to `1151` pass the kernel check with their stored values. -/
theorem forcingRows_check143 : ∀ r < 8,
    forcingRowCheckAt (1144 + r + 1) (forcingRowSumsList143.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1145_check
  · exact forcingRowSums1146_check
  · exact forcingRowSums1147_check
  · exact forcingRowSums1148_check
  · exact forcingRowSums1149_check
  · exact forcingRowSums1150_check
  · exact forcingRowSums1151_check
  · exact forcingRowSums1152_check

end NavierStokes.Nonuniqueness.Exact.November
