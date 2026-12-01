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
# The rows `0` to `7` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `0` to `7` add to it?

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

* `forcingRowSums0001` to `forcingRowSums0008`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0001_check` to `forcingRowSums0008_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList000`, `forcingRows_check000`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0001 : ℕ :=
  computed_nat% (forcingRowSumsAt 1)

/-- The row of the node `1` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0001_check : forcingRowCheckAt 1 forcingRowSums0001 = true := by
  cega

/-- The stored value of the row of the node `2`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0002 : ℕ :=
  computed_nat% (forcingRowSumsAt 2)

/-- The row of the node `2` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0002_check : forcingRowCheckAt 2 forcingRowSums0002 = true := by
  cega

/-- The stored value of the row of the node `3`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0003 : ℕ :=
  computed_nat% (forcingRowSumsAt 3)

/-- The row of the node `3` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0003_check : forcingRowCheckAt 3 forcingRowSums0003 = true := by
  cega

/-- The stored value of the row of the node `4`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0004 : ℕ :=
  computed_nat% (forcingRowSumsAt 4)

/-- The row of the node `4` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0004_check : forcingRowCheckAt 4 forcingRowSums0004 = true := by
  cega

/-- The stored value of the row of the node `5`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0005 : ℕ :=
  computed_nat% (forcingRowSumsAt 5)

/-- The row of the node `5` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0005_check : forcingRowCheckAt 5 forcingRowSums0005 = true := by
  cega

/-- The stored value of the row of the node `6`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0006 : ℕ :=
  computed_nat% (forcingRowSumsAt 6)

/-- The row of the node `6` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0006_check : forcingRowCheckAt 6 forcingRowSums0006 = true := by
  cega

/-- The stored value of the row of the node `7`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0007 : ℕ :=
  computed_nat% (forcingRowSumsAt 7)

/-- The row of the node `7` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0007_check : forcingRowCheckAt 7 forcingRowSums0007 = true := by
  cega

/-- The stored value of the row of the node `8`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0008 : ℕ :=
  computed_nat% (forcingRowSumsAt 8)

/-- The row of the node `8` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0008_check : forcingRowCheckAt 8 forcingRowSums0008 = true := by
  cega

/-- The stored values of the rows `0` to `7`. -/
def forcingRowSumsList000 : List ℕ := [
  forcingRowSums0001, forcingRowSums0002, forcingRowSums0003, forcingRowSums0004,
  forcingRowSums0005, forcingRowSums0006, forcingRowSums0007, forcingRowSums0008]

/-- The rows `0` to `7` pass the kernel check with their stored values. -/
theorem forcingRows_check000 : ∀ r < 8,
    forcingRowCheckAt (0 + r + 1) (forcingRowSumsList000.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0001_check
  · exact forcingRowSums0002_check
  · exact forcingRowSums0003_check
  · exact forcingRowSums0004_check
  · exact forcingRowSums0005_check
  · exact forcingRowSums0006_check
  · exact forcingRowSums0007_check
  · exact forcingRowSums0008_check

end NavierStokes.Nonuniqueness.Exact.November
