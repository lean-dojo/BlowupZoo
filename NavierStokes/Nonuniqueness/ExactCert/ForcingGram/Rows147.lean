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
# The rows `1176` to `1183` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1176` to `1183` add to it?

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

* `forcingRowSums1177` to `forcingRowSums1184`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1177_check` to `forcingRowSums1184_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList147`, `forcingRows_check147`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1177`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1177 : ℕ :=
  computed_nat% (forcingRowSumsAt 1177)

/-- The row of the node `1177` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1177_check : forcingRowCheckAt 1177 forcingRowSums1177 = true := by
  cega

/-- The stored value of the row of the node `1178`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1178 : ℕ :=
  computed_nat% (forcingRowSumsAt 1178)

/-- The row of the node `1178` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1178_check : forcingRowCheckAt 1178 forcingRowSums1178 = true := by
  cega

/-- The stored value of the row of the node `1179`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1179 : ℕ :=
  computed_nat% (forcingRowSumsAt 1179)

/-- The row of the node `1179` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1179_check : forcingRowCheckAt 1179 forcingRowSums1179 = true := by
  cega

/-- The stored value of the row of the node `1180`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1180 : ℕ :=
  computed_nat% (forcingRowSumsAt 1180)

/-- The row of the node `1180` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1180_check : forcingRowCheckAt 1180 forcingRowSums1180 = true := by
  cega

/-- The stored value of the row of the node `1181`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1181 : ℕ :=
  computed_nat% (forcingRowSumsAt 1181)

/-- The row of the node `1181` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1181_check : forcingRowCheckAt 1181 forcingRowSums1181 = true := by
  cega

/-- The stored value of the row of the node `1182`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1182 : ℕ :=
  computed_nat% (forcingRowSumsAt 1182)

/-- The row of the node `1182` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1182_check : forcingRowCheckAt 1182 forcingRowSums1182 = true := by
  cega

/-- The stored value of the row of the node `1183`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1183 : ℕ :=
  computed_nat% (forcingRowSumsAt 1183)

/-- The row of the node `1183` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1183_check : forcingRowCheckAt 1183 forcingRowSums1183 = true := by
  cega

/-- The stored value of the row of the node `1184`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1184 : ℕ :=
  computed_nat% (forcingRowSumsAt 1184)

/-- The row of the node `1184` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1184_check : forcingRowCheckAt 1184 forcingRowSums1184 = true := by
  cega

/-- The stored values of the rows `1176` to `1183`. -/
def forcingRowSumsList147 : List ℕ := [
  forcingRowSums1177, forcingRowSums1178, forcingRowSums1179, forcingRowSums1180,
  forcingRowSums1181, forcingRowSums1182, forcingRowSums1183, forcingRowSums1184]

/-- The rows `1176` to `1183` pass the kernel check with their stored values. -/
theorem forcingRows_check147 : ∀ r < 8,
    forcingRowCheckAt (1176 + r + 1) (forcingRowSumsList147.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1177_check
  · exact forcingRowSums1178_check
  · exact forcingRowSums1179_check
  · exact forcingRowSums1180_check
  · exact forcingRowSums1181_check
  · exact forcingRowSums1182_check
  · exact forcingRowSums1183_check
  · exact forcingRowSums1184_check

end NavierStokes.Nonuniqueness.Exact.November
