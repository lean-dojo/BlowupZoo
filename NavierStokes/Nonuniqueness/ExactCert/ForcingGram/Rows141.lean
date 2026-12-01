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
# The rows `1128` to `1135` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1128` to `1135` add to it?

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

* `forcingRowSums1129` to `forcingRowSums1136`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1129_check` to `forcingRowSums1136_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList141`, `forcingRows_check141`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1129`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1129 : ℕ :=
  computed_nat% (forcingRowSumsAt 1129)

/-- The row of the node `1129` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1129_check : forcingRowCheckAt 1129 forcingRowSums1129 = true := by
  cega

/-- The stored value of the row of the node `1130`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1130 : ℕ :=
  computed_nat% (forcingRowSumsAt 1130)

/-- The row of the node `1130` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1130_check : forcingRowCheckAt 1130 forcingRowSums1130 = true := by
  cega

/-- The stored value of the row of the node `1131`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1131 : ℕ :=
  computed_nat% (forcingRowSumsAt 1131)

/-- The row of the node `1131` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1131_check : forcingRowCheckAt 1131 forcingRowSums1131 = true := by
  cega

/-- The stored value of the row of the node `1132`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1132 : ℕ :=
  computed_nat% (forcingRowSumsAt 1132)

/-- The row of the node `1132` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1132_check : forcingRowCheckAt 1132 forcingRowSums1132 = true := by
  cega

/-- The stored value of the row of the node `1133`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1133 : ℕ :=
  computed_nat% (forcingRowSumsAt 1133)

/-- The row of the node `1133` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1133_check : forcingRowCheckAt 1133 forcingRowSums1133 = true := by
  cega

/-- The stored value of the row of the node `1134`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1134 : ℕ :=
  computed_nat% (forcingRowSumsAt 1134)

/-- The row of the node `1134` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1134_check : forcingRowCheckAt 1134 forcingRowSums1134 = true := by
  cega

/-- The stored value of the row of the node `1135`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1135 : ℕ :=
  computed_nat% (forcingRowSumsAt 1135)

/-- The row of the node `1135` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1135_check : forcingRowCheckAt 1135 forcingRowSums1135 = true := by
  cega

/-- The stored value of the row of the node `1136`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1136 : ℕ :=
  computed_nat% (forcingRowSumsAt 1136)

/-- The row of the node `1136` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1136_check : forcingRowCheckAt 1136 forcingRowSums1136 = true := by
  cega

/-- The stored values of the rows `1128` to `1135`. -/
def forcingRowSumsList141 : List ℕ := [
  forcingRowSums1129, forcingRowSums1130, forcingRowSums1131, forcingRowSums1132,
  forcingRowSums1133, forcingRowSums1134, forcingRowSums1135, forcingRowSums1136]

/-- The rows `1128` to `1135` pass the kernel check with their stored values. -/
theorem forcingRows_check141 : ∀ r < 8,
    forcingRowCheckAt (1128 + r + 1) (forcingRowSumsList141.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1129_check
  · exact forcingRowSums1130_check
  · exact forcingRowSums1131_check
  · exact forcingRowSums1132_check
  · exact forcingRowSums1133_check
  · exact forcingRowSums1134_check
  · exact forcingRowSums1135_check
  · exact forcingRowSums1136_check

end NavierStokes.Nonuniqueness.Exact.November
