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
# The rows `160` to `167` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `160` to `167` add to it?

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

* `forcingRowSums0161` to `forcingRowSums0168`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0161_check` to `forcingRowSums0168_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList020`, `forcingRows_check020`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `161`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0161 : ℕ :=
  computed_nat% (forcingRowSumsAt 161)

/-- The row of the node `161` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0161_check : forcingRowCheckAt 161 forcingRowSums0161 = true := by
  cega

/-- The stored value of the row of the node `162`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0162 : ℕ :=
  computed_nat% (forcingRowSumsAt 162)

/-- The row of the node `162` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0162_check : forcingRowCheckAt 162 forcingRowSums0162 = true := by
  cega

/-- The stored value of the row of the node `163`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0163 : ℕ :=
  computed_nat% (forcingRowSumsAt 163)

/-- The row of the node `163` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0163_check : forcingRowCheckAt 163 forcingRowSums0163 = true := by
  cega

/-- The stored value of the row of the node `164`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0164 : ℕ :=
  computed_nat% (forcingRowSumsAt 164)

/-- The row of the node `164` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0164_check : forcingRowCheckAt 164 forcingRowSums0164 = true := by
  cega

/-- The stored value of the row of the node `165`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0165 : ℕ :=
  computed_nat% (forcingRowSumsAt 165)

/-- The row of the node `165` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0165_check : forcingRowCheckAt 165 forcingRowSums0165 = true := by
  cega

/-- The stored value of the row of the node `166`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0166 : ℕ :=
  computed_nat% (forcingRowSumsAt 166)

/-- The row of the node `166` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0166_check : forcingRowCheckAt 166 forcingRowSums0166 = true := by
  cega

/-- The stored value of the row of the node `167`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0167 : ℕ :=
  computed_nat% (forcingRowSumsAt 167)

/-- The row of the node `167` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0167_check : forcingRowCheckAt 167 forcingRowSums0167 = true := by
  cega

/-- The stored value of the row of the node `168`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0168 : ℕ :=
  computed_nat% (forcingRowSumsAt 168)

/-- The row of the node `168` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0168_check : forcingRowCheckAt 168 forcingRowSums0168 = true := by
  cega

/-- The stored values of the rows `160` to `167`. -/
def forcingRowSumsList020 : List ℕ := [
  forcingRowSums0161, forcingRowSums0162, forcingRowSums0163, forcingRowSums0164,
  forcingRowSums0165, forcingRowSums0166, forcingRowSums0167, forcingRowSums0168]

/-- The rows `160` to `167` pass the kernel check with their stored values. -/
theorem forcingRows_check020 : ∀ r < 8,
    forcingRowCheckAt (160 + r + 1) (forcingRowSumsList020.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0161_check
  · exact forcingRowSums0162_check
  · exact forcingRowSums0163_check
  · exact forcingRowSums0164_check
  · exact forcingRowSums0165_check
  · exact forcingRowSums0166_check
  · exact forcingRowSums0167_check
  · exact forcingRowSums0168_check

end NavierStokes.Nonuniqueness.Exact.November
