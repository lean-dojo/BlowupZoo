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
# The rows `1184` to `1191` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1184` to `1191` add to it?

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

* `forcingRowSums1185` to `forcingRowSums1192`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1185_check` to `forcingRowSums1192_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList148`, `forcingRows_check148`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1185`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1185 : ℕ :=
  computed_nat% (forcingRowSumsAt 1185)

/-- The row of the node `1185` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1185_check : forcingRowCheckAt 1185 forcingRowSums1185 = true := by
  cega

/-- The stored value of the row of the node `1186`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1186 : ℕ :=
  computed_nat% (forcingRowSumsAt 1186)

/-- The row of the node `1186` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1186_check : forcingRowCheckAt 1186 forcingRowSums1186 = true := by
  cega

/-- The stored value of the row of the node `1187`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1187 : ℕ :=
  computed_nat% (forcingRowSumsAt 1187)

/-- The row of the node `1187` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1187_check : forcingRowCheckAt 1187 forcingRowSums1187 = true := by
  cega

/-- The stored value of the row of the node `1188`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1188 : ℕ :=
  computed_nat% (forcingRowSumsAt 1188)

/-- The row of the node `1188` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1188_check : forcingRowCheckAt 1188 forcingRowSums1188 = true := by
  cega

/-- The stored value of the row of the node `1189`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1189 : ℕ :=
  computed_nat% (forcingRowSumsAt 1189)

/-- The row of the node `1189` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1189_check : forcingRowCheckAt 1189 forcingRowSums1189 = true := by
  cega

/-- The stored value of the row of the node `1190`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1190 : ℕ :=
  computed_nat% (forcingRowSumsAt 1190)

/-- The row of the node `1190` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1190_check : forcingRowCheckAt 1190 forcingRowSums1190 = true := by
  cega

/-- The stored value of the row of the node `1191`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1191 : ℕ :=
  computed_nat% (forcingRowSumsAt 1191)

/-- The row of the node `1191` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1191_check : forcingRowCheckAt 1191 forcingRowSums1191 = true := by
  cega

/-- The stored value of the row of the node `1192`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1192 : ℕ :=
  computed_nat% (forcingRowSumsAt 1192)

/-- The row of the node `1192` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1192_check : forcingRowCheckAt 1192 forcingRowSums1192 = true := by
  cega

/-- The stored values of the rows `1184` to `1191`. -/
def forcingRowSumsList148 : List ℕ := [
  forcingRowSums1185, forcingRowSums1186, forcingRowSums1187, forcingRowSums1188,
  forcingRowSums1189, forcingRowSums1190, forcingRowSums1191, forcingRowSums1192]

/-- The rows `1184` to `1191` pass the kernel check with their stored values. -/
theorem forcingRows_check148 : ∀ r < 8,
    forcingRowCheckAt (1184 + r + 1) (forcingRowSumsList148.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1185_check
  · exact forcingRowSums1186_check
  · exact forcingRowSums1187_check
  · exact forcingRowSums1188_check
  · exact forcingRowSums1189_check
  · exact forcingRowSums1190_check
  · exact forcingRowSums1191_check
  · exact forcingRowSums1192_check

end NavierStokes.Nonuniqueness.Exact.November
