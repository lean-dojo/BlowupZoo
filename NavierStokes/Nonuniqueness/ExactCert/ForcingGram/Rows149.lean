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
# The rows `1192` to `1199` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1192` to `1199` add to it?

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

* `forcingRowSums1193` to `forcingRowSums1200`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1193_check` to `forcingRowSums1200_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList149`, `forcingRows_check149`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1193`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1193 : ℕ :=
  computed_nat% (forcingRowSumsAt 1193)

/-- The row of the node `1193` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1193_check : forcingRowCheckAt 1193 forcingRowSums1193 = true := by
  cega

/-- The stored value of the row of the node `1194`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1194 : ℕ :=
  computed_nat% (forcingRowSumsAt 1194)

/-- The row of the node `1194` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1194_check : forcingRowCheckAt 1194 forcingRowSums1194 = true := by
  cega

/-- The stored value of the row of the node `1195`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1195 : ℕ :=
  computed_nat% (forcingRowSumsAt 1195)

/-- The row of the node `1195` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1195_check : forcingRowCheckAt 1195 forcingRowSums1195 = true := by
  cega

/-- The stored value of the row of the node `1196`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1196 : ℕ :=
  computed_nat% (forcingRowSumsAt 1196)

/-- The row of the node `1196` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1196_check : forcingRowCheckAt 1196 forcingRowSums1196 = true := by
  cega

/-- The stored value of the row of the node `1197`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1197 : ℕ :=
  computed_nat% (forcingRowSumsAt 1197)

/-- The row of the node `1197` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1197_check : forcingRowCheckAt 1197 forcingRowSums1197 = true := by
  cega

/-- The stored value of the row of the node `1198`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1198 : ℕ :=
  computed_nat% (forcingRowSumsAt 1198)

/-- The row of the node `1198` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1198_check : forcingRowCheckAt 1198 forcingRowSums1198 = true := by
  cega

/-- The stored value of the row of the node `1199`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1199 : ℕ :=
  computed_nat% (forcingRowSumsAt 1199)

/-- The row of the node `1199` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1199_check : forcingRowCheckAt 1199 forcingRowSums1199 = true := by
  cega

/-- The stored value of the row of the node `1200`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1200 : ℕ :=
  computed_nat% (forcingRowSumsAt 1200)

/-- The row of the node `1200` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1200_check : forcingRowCheckAt 1200 forcingRowSums1200 = true := by
  cega

/-- The stored values of the rows `1192` to `1199`. -/
def forcingRowSumsList149 : List ℕ := [
  forcingRowSums1193, forcingRowSums1194, forcingRowSums1195, forcingRowSums1196,
  forcingRowSums1197, forcingRowSums1198, forcingRowSums1199, forcingRowSums1200]

/-- The rows `1192` to `1199` pass the kernel check with their stored values. -/
theorem forcingRows_check149 : ∀ r < 8,
    forcingRowCheckAt (1192 + r + 1) (forcingRowSumsList149.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1193_check
  · exact forcingRowSums1194_check
  · exact forcingRowSums1195_check
  · exact forcingRowSums1196_check
  · exact forcingRowSums1197_check
  · exact forcingRowSums1198_check
  · exact forcingRowSums1199_check
  · exact forcingRowSums1200_check

end NavierStokes.Nonuniqueness.Exact.November
