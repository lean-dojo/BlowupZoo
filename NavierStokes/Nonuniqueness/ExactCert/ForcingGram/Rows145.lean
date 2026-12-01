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
# The rows `1160` to `1167` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1160` to `1167` add to it?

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

* `forcingRowSums1161` to `forcingRowSums1168`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1161_check` to `forcingRowSums1168_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList145`, `forcingRows_check145`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1161`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1161 : ℕ :=
  computed_nat% (forcingRowSumsAt 1161)

/-- The row of the node `1161` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1161_check : forcingRowCheckAt 1161 forcingRowSums1161 = true := by
  cega

/-- The stored value of the row of the node `1162`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1162 : ℕ :=
  computed_nat% (forcingRowSumsAt 1162)

/-- The row of the node `1162` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1162_check : forcingRowCheckAt 1162 forcingRowSums1162 = true := by
  cega

/-- The stored value of the row of the node `1163`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1163 : ℕ :=
  computed_nat% (forcingRowSumsAt 1163)

/-- The row of the node `1163` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1163_check : forcingRowCheckAt 1163 forcingRowSums1163 = true := by
  cega

/-- The stored value of the row of the node `1164`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1164 : ℕ :=
  computed_nat% (forcingRowSumsAt 1164)

/-- The row of the node `1164` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1164_check : forcingRowCheckAt 1164 forcingRowSums1164 = true := by
  cega

/-- The stored value of the row of the node `1165`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1165 : ℕ :=
  computed_nat% (forcingRowSumsAt 1165)

/-- The row of the node `1165` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1165_check : forcingRowCheckAt 1165 forcingRowSums1165 = true := by
  cega

/-- The stored value of the row of the node `1166`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1166 : ℕ :=
  computed_nat% (forcingRowSumsAt 1166)

/-- The row of the node `1166` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1166_check : forcingRowCheckAt 1166 forcingRowSums1166 = true := by
  cega

/-- The stored value of the row of the node `1167`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1167 : ℕ :=
  computed_nat% (forcingRowSumsAt 1167)

/-- The row of the node `1167` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1167_check : forcingRowCheckAt 1167 forcingRowSums1167 = true := by
  cega

/-- The stored value of the row of the node `1168`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1168 : ℕ :=
  computed_nat% (forcingRowSumsAt 1168)

/-- The row of the node `1168` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1168_check : forcingRowCheckAt 1168 forcingRowSums1168 = true := by
  cega

/-- The stored values of the rows `1160` to `1167`. -/
def forcingRowSumsList145 : List ℕ := [
  forcingRowSums1161, forcingRowSums1162, forcingRowSums1163, forcingRowSums1164,
  forcingRowSums1165, forcingRowSums1166, forcingRowSums1167, forcingRowSums1168]

/-- The rows `1160` to `1167` pass the kernel check with their stored values. -/
theorem forcingRows_check145 : ∀ r < 8,
    forcingRowCheckAt (1160 + r + 1) (forcingRowSumsList145.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1161_check
  · exact forcingRowSums1162_check
  · exact forcingRowSums1163_check
  · exact forcingRowSums1164_check
  · exact forcingRowSums1165_check
  · exact forcingRowSums1166_check
  · exact forcingRowSums1167_check
  · exact forcingRowSums1168_check

end NavierStokes.Nonuniqueness.Exact.November
