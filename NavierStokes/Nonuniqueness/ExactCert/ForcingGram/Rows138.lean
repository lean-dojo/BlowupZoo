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
# The rows `1104` to `1111` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1104` to `1111` add to it?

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

* `forcingRowSums1105` to `forcingRowSums1112`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1105_check` to `forcingRowSums1112_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList138`, `forcingRows_check138`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1105`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1105 : ℕ :=
  computed_nat% (forcingRowSumsAt 1105)

/-- The row of the node `1105` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1105_check : forcingRowCheckAt 1105 forcingRowSums1105 = true := by
  cega

/-- The stored value of the row of the node `1106`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1106 : ℕ :=
  computed_nat% (forcingRowSumsAt 1106)

/-- The row of the node `1106` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1106_check : forcingRowCheckAt 1106 forcingRowSums1106 = true := by
  cega

/-- The stored value of the row of the node `1107`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1107 : ℕ :=
  computed_nat% (forcingRowSumsAt 1107)

/-- The row of the node `1107` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1107_check : forcingRowCheckAt 1107 forcingRowSums1107 = true := by
  cega

/-- The stored value of the row of the node `1108`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1108 : ℕ :=
  computed_nat% (forcingRowSumsAt 1108)

/-- The row of the node `1108` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1108_check : forcingRowCheckAt 1108 forcingRowSums1108 = true := by
  cega

/-- The stored value of the row of the node `1109`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1109 : ℕ :=
  computed_nat% (forcingRowSumsAt 1109)

/-- The row of the node `1109` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1109_check : forcingRowCheckAt 1109 forcingRowSums1109 = true := by
  cega

/-- The stored value of the row of the node `1110`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1110 : ℕ :=
  computed_nat% (forcingRowSumsAt 1110)

/-- The row of the node `1110` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1110_check : forcingRowCheckAt 1110 forcingRowSums1110 = true := by
  cega

/-- The stored value of the row of the node `1111`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1111 : ℕ :=
  computed_nat% (forcingRowSumsAt 1111)

/-- The row of the node `1111` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1111_check : forcingRowCheckAt 1111 forcingRowSums1111 = true := by
  cega

/-- The stored value of the row of the node `1112`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1112 : ℕ :=
  computed_nat% (forcingRowSumsAt 1112)

/-- The row of the node `1112` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1112_check : forcingRowCheckAt 1112 forcingRowSums1112 = true := by
  cega

/-- The stored values of the rows `1104` to `1111`. -/
def forcingRowSumsList138 : List ℕ := [
  forcingRowSums1105, forcingRowSums1106, forcingRowSums1107, forcingRowSums1108,
  forcingRowSums1109, forcingRowSums1110, forcingRowSums1111, forcingRowSums1112]

/-- The rows `1104` to `1111` pass the kernel check with their stored values. -/
theorem forcingRows_check138 : ∀ r < 8,
    forcingRowCheckAt (1104 + r + 1) (forcingRowSumsList138.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1105_check
  · exact forcingRowSums1106_check
  · exact forcingRowSums1107_check
  · exact forcingRowSums1108_check
  · exact forcingRowSums1109_check
  · exact forcingRowSums1110_check
  · exact forcingRowSums1111_check
  · exact forcingRowSums1112_check

end NavierStokes.Nonuniqueness.Exact.November
