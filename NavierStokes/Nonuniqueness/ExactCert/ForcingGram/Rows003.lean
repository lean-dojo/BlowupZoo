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
# The rows `24` to `31` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `24` to `31` add to it?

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

* `forcingRowSums0025` to `forcingRowSums0032`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0025_check` to `forcingRowSums0032_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList003`, `forcingRows_check003`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `25`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0025 : ℕ :=
  computed_nat% (forcingRowSumsAt 25)

/-- The row of the node `25` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0025_check : forcingRowCheckAt 25 forcingRowSums0025 = true := by
  cega

/-- The stored value of the row of the node `26`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0026 : ℕ :=
  computed_nat% (forcingRowSumsAt 26)

/-- The row of the node `26` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0026_check : forcingRowCheckAt 26 forcingRowSums0026 = true := by
  cega

/-- The stored value of the row of the node `27`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0027 : ℕ :=
  computed_nat% (forcingRowSumsAt 27)

/-- The row of the node `27` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0027_check : forcingRowCheckAt 27 forcingRowSums0027 = true := by
  cega

/-- The stored value of the row of the node `28`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0028 : ℕ :=
  computed_nat% (forcingRowSumsAt 28)

/-- The row of the node `28` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0028_check : forcingRowCheckAt 28 forcingRowSums0028 = true := by
  cega

/-- The stored value of the row of the node `29`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0029 : ℕ :=
  computed_nat% (forcingRowSumsAt 29)

/-- The row of the node `29` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0029_check : forcingRowCheckAt 29 forcingRowSums0029 = true := by
  cega

/-- The stored value of the row of the node `30`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0030 : ℕ :=
  computed_nat% (forcingRowSumsAt 30)

/-- The row of the node `30` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0030_check : forcingRowCheckAt 30 forcingRowSums0030 = true := by
  cega

/-- The stored value of the row of the node `31`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0031 : ℕ :=
  computed_nat% (forcingRowSumsAt 31)

/-- The row of the node `31` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0031_check : forcingRowCheckAt 31 forcingRowSums0031 = true := by
  cega

/-- The stored value of the row of the node `32`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0032 : ℕ :=
  computed_nat% (forcingRowSumsAt 32)

/-- The row of the node `32` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0032_check : forcingRowCheckAt 32 forcingRowSums0032 = true := by
  cega

/-- The stored values of the rows `24` to `31`. -/
def forcingRowSumsList003 : List ℕ := [
  forcingRowSums0025, forcingRowSums0026, forcingRowSums0027, forcingRowSums0028,
  forcingRowSums0029, forcingRowSums0030, forcingRowSums0031, forcingRowSums0032]

/-- The rows `24` to `31` pass the kernel check with their stored values. -/
theorem forcingRows_check003 : ∀ r < 8,
    forcingRowCheckAt (24 + r + 1) (forcingRowSumsList003.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0025_check
  · exact forcingRowSums0026_check
  · exact forcingRowSums0027_check
  · exact forcingRowSums0028_check
  · exact forcingRowSums0029_check
  · exact forcingRowSums0030_check
  · exact forcingRowSums0031_check
  · exact forcingRowSums0032_check

end NavierStokes.Nonuniqueness.Exact.November
