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
# The rows `824` to `831` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `824` to `831` add to it?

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

* `forcingRowSums0825` to `forcingRowSums0832`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0825_check` to `forcingRowSums0832_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList103`, `forcingRows_check103`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `825`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0825 : ℕ :=
  computed_nat% (forcingRowSumsAt 825)

/-- The row of the node `825` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0825_check : forcingRowCheckAt 825 forcingRowSums0825 = true := by
  cega

/-- The stored value of the row of the node `826`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0826 : ℕ :=
  computed_nat% (forcingRowSumsAt 826)

/-- The row of the node `826` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0826_check : forcingRowCheckAt 826 forcingRowSums0826 = true := by
  cega

/-- The stored value of the row of the node `827`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0827 : ℕ :=
  computed_nat% (forcingRowSumsAt 827)

/-- The row of the node `827` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0827_check : forcingRowCheckAt 827 forcingRowSums0827 = true := by
  cega

/-- The stored value of the row of the node `828`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0828 : ℕ :=
  computed_nat% (forcingRowSumsAt 828)

/-- The row of the node `828` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0828_check : forcingRowCheckAt 828 forcingRowSums0828 = true := by
  cega

/-- The stored value of the row of the node `829`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0829 : ℕ :=
  computed_nat% (forcingRowSumsAt 829)

/-- The row of the node `829` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0829_check : forcingRowCheckAt 829 forcingRowSums0829 = true := by
  cega

/-- The stored value of the row of the node `830`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0830 : ℕ :=
  computed_nat% (forcingRowSumsAt 830)

/-- The row of the node `830` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0830_check : forcingRowCheckAt 830 forcingRowSums0830 = true := by
  cega

/-- The stored value of the row of the node `831`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0831 : ℕ :=
  computed_nat% (forcingRowSumsAt 831)

/-- The row of the node `831` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0831_check : forcingRowCheckAt 831 forcingRowSums0831 = true := by
  cega

/-- The stored value of the row of the node `832`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0832 : ℕ :=
  computed_nat% (forcingRowSumsAt 832)

/-- The row of the node `832` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0832_check : forcingRowCheckAt 832 forcingRowSums0832 = true := by
  cega

/-- The stored values of the rows `824` to `831`. -/
def forcingRowSumsList103 : List ℕ := [
  forcingRowSums0825, forcingRowSums0826, forcingRowSums0827, forcingRowSums0828,
  forcingRowSums0829, forcingRowSums0830, forcingRowSums0831, forcingRowSums0832]

/-- The rows `824` to `831` pass the kernel check with their stored values. -/
theorem forcingRows_check103 : ∀ r < 8,
    forcingRowCheckAt (824 + r + 1) (forcingRowSumsList103.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0825_check
  · exact forcingRowSums0826_check
  · exact forcingRowSums0827_check
  · exact forcingRowSums0828_check
  · exact forcingRowSums0829_check
  · exact forcingRowSums0830_check
  · exact forcingRowSums0831_check
  · exact forcingRowSums0832_check

end NavierStokes.Nonuniqueness.Exact.November
