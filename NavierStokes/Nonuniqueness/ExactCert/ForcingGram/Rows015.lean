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
# The rows `120` to `127` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `120` to `127` add to it?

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

* `forcingRowSums0121` to `forcingRowSums0128`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0121_check` to `forcingRowSums0128_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList015`, `forcingRows_check015`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `121`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0121 : ℕ :=
  computed_nat% (forcingRowSumsAt 121)

/-- The row of the node `121` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0121_check : forcingRowCheckAt 121 forcingRowSums0121 = true := by
  cega

/-- The stored value of the row of the node `122`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0122 : ℕ :=
  computed_nat% (forcingRowSumsAt 122)

/-- The row of the node `122` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0122_check : forcingRowCheckAt 122 forcingRowSums0122 = true := by
  cega

/-- The stored value of the row of the node `123`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0123 : ℕ :=
  computed_nat% (forcingRowSumsAt 123)

/-- The row of the node `123` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0123_check : forcingRowCheckAt 123 forcingRowSums0123 = true := by
  cega

/-- The stored value of the row of the node `124`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0124 : ℕ :=
  computed_nat% (forcingRowSumsAt 124)

/-- The row of the node `124` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0124_check : forcingRowCheckAt 124 forcingRowSums0124 = true := by
  cega

/-- The stored value of the row of the node `125`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0125 : ℕ :=
  computed_nat% (forcingRowSumsAt 125)

/-- The row of the node `125` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0125_check : forcingRowCheckAt 125 forcingRowSums0125 = true := by
  cega

/-- The stored value of the row of the node `126`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0126 : ℕ :=
  computed_nat% (forcingRowSumsAt 126)

/-- The row of the node `126` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0126_check : forcingRowCheckAt 126 forcingRowSums0126 = true := by
  cega

/-- The stored value of the row of the node `127`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0127 : ℕ :=
  computed_nat% (forcingRowSumsAt 127)

/-- The row of the node `127` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0127_check : forcingRowCheckAt 127 forcingRowSums0127 = true := by
  cega

/-- The stored value of the row of the node `128`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0128 : ℕ :=
  computed_nat% (forcingRowSumsAt 128)

/-- The row of the node `128` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0128_check : forcingRowCheckAt 128 forcingRowSums0128 = true := by
  cega

/-- The stored values of the rows `120` to `127`. -/
def forcingRowSumsList015 : List ℕ := [
  forcingRowSums0121, forcingRowSums0122, forcingRowSums0123, forcingRowSums0124,
  forcingRowSums0125, forcingRowSums0126, forcingRowSums0127, forcingRowSums0128]

/-- The rows `120` to `127` pass the kernel check with their stored values. -/
theorem forcingRows_check015 : ∀ r < 8,
    forcingRowCheckAt (120 + r + 1) (forcingRowSumsList015.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0121_check
  · exact forcingRowSums0122_check
  · exact forcingRowSums0123_check
  · exact forcingRowSums0124_check
  · exact forcingRowSums0125_check
  · exact forcingRowSums0126_check
  · exact forcingRowSums0127_check
  · exact forcingRowSums0128_check

end NavierStokes.Nonuniqueness.Exact.November
