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
# The rows `1152` to `1159` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1152` to `1159` add to it?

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

* `forcingRowSums1153` to `forcingRowSums1160`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1153_check` to `forcingRowSums1160_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList144`, `forcingRows_check144`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1153`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1153 : ℕ :=
  computed_nat% (forcingRowSumsAt 1153)

/-- The row of the node `1153` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1153_check : forcingRowCheckAt 1153 forcingRowSums1153 = true := by
  cega

/-- The stored value of the row of the node `1154`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1154 : ℕ :=
  computed_nat% (forcingRowSumsAt 1154)

/-- The row of the node `1154` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1154_check : forcingRowCheckAt 1154 forcingRowSums1154 = true := by
  cega

/-- The stored value of the row of the node `1155`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1155 : ℕ :=
  computed_nat% (forcingRowSumsAt 1155)

/-- The row of the node `1155` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1155_check : forcingRowCheckAt 1155 forcingRowSums1155 = true := by
  cega

/-- The stored value of the row of the node `1156`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1156 : ℕ :=
  computed_nat% (forcingRowSumsAt 1156)

/-- The row of the node `1156` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1156_check : forcingRowCheckAt 1156 forcingRowSums1156 = true := by
  cega

/-- The stored value of the row of the node `1157`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1157 : ℕ :=
  computed_nat% (forcingRowSumsAt 1157)

/-- The row of the node `1157` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1157_check : forcingRowCheckAt 1157 forcingRowSums1157 = true := by
  cega

/-- The stored value of the row of the node `1158`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1158 : ℕ :=
  computed_nat% (forcingRowSumsAt 1158)

/-- The row of the node `1158` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1158_check : forcingRowCheckAt 1158 forcingRowSums1158 = true := by
  cega

/-- The stored value of the row of the node `1159`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1159 : ℕ :=
  computed_nat% (forcingRowSumsAt 1159)

/-- The row of the node `1159` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1159_check : forcingRowCheckAt 1159 forcingRowSums1159 = true := by
  cega

/-- The stored value of the row of the node `1160`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1160 : ℕ :=
  computed_nat% (forcingRowSumsAt 1160)

/-- The row of the node `1160` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1160_check : forcingRowCheckAt 1160 forcingRowSums1160 = true := by
  cega

/-- The stored values of the rows `1152` to `1159`. -/
def forcingRowSumsList144 : List ℕ := [
  forcingRowSums1153, forcingRowSums1154, forcingRowSums1155, forcingRowSums1156,
  forcingRowSums1157, forcingRowSums1158, forcingRowSums1159, forcingRowSums1160]

/-- The rows `1152` to `1159` pass the kernel check with their stored values. -/
theorem forcingRows_check144 : ∀ r < 8,
    forcingRowCheckAt (1152 + r + 1) (forcingRowSumsList144.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1153_check
  · exact forcingRowSums1154_check
  · exact forcingRowSums1155_check
  · exact forcingRowSums1156_check
  · exact forcingRowSums1157_check
  · exact forcingRowSums1158_check
  · exact forcingRowSums1159_check
  · exact forcingRowSums1160_check

end NavierStokes.Nonuniqueness.Exact.November
