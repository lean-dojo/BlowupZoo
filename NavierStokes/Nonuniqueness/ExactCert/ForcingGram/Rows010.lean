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
# The rows `80` to `87` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `80` to `87` add to it?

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

* `forcingRowSums0081` to `forcingRowSums0088`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0081_check` to `forcingRowSums0088_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList010`, `forcingRows_check010`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `81`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0081 : ℕ :=
  computed_nat% (forcingRowSumsAt 81)

/-- The row of the node `81` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0081_check : forcingRowCheckAt 81 forcingRowSums0081 = true := by
  cega

/-- The stored value of the row of the node `82`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0082 : ℕ :=
  computed_nat% (forcingRowSumsAt 82)

/-- The row of the node `82` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0082_check : forcingRowCheckAt 82 forcingRowSums0082 = true := by
  cega

/-- The stored value of the row of the node `83`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0083 : ℕ :=
  computed_nat% (forcingRowSumsAt 83)

/-- The row of the node `83` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0083_check : forcingRowCheckAt 83 forcingRowSums0083 = true := by
  cega

/-- The stored value of the row of the node `84`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0084 : ℕ :=
  computed_nat% (forcingRowSumsAt 84)

/-- The row of the node `84` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0084_check : forcingRowCheckAt 84 forcingRowSums0084 = true := by
  cega

/-- The stored value of the row of the node `85`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0085 : ℕ :=
  computed_nat% (forcingRowSumsAt 85)

/-- The row of the node `85` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0085_check : forcingRowCheckAt 85 forcingRowSums0085 = true := by
  cega

/-- The stored value of the row of the node `86`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0086 : ℕ :=
  computed_nat% (forcingRowSumsAt 86)

/-- The row of the node `86` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0086_check : forcingRowCheckAt 86 forcingRowSums0086 = true := by
  cega

/-- The stored value of the row of the node `87`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0087 : ℕ :=
  computed_nat% (forcingRowSumsAt 87)

/-- The row of the node `87` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0087_check : forcingRowCheckAt 87 forcingRowSums0087 = true := by
  cega

/-- The stored value of the row of the node `88`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0088 : ℕ :=
  computed_nat% (forcingRowSumsAt 88)

/-- The row of the node `88` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0088_check : forcingRowCheckAt 88 forcingRowSums0088 = true := by
  cega

/-- The stored values of the rows `80` to `87`. -/
def forcingRowSumsList010 : List ℕ := [
  forcingRowSums0081, forcingRowSums0082, forcingRowSums0083, forcingRowSums0084,
  forcingRowSums0085, forcingRowSums0086, forcingRowSums0087, forcingRowSums0088]

/-- The rows `80` to `87` pass the kernel check with their stored values. -/
theorem forcingRows_check010 : ∀ r < 8,
    forcingRowCheckAt (80 + r + 1) (forcingRowSumsList010.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0081_check
  · exact forcingRowSums0082_check
  · exact forcingRowSums0083_check
  · exact forcingRowSums0084_check
  · exact forcingRowSums0085_check
  · exact forcingRowSums0086_check
  · exact forcingRowSums0087_check
  · exact forcingRowSums0088_check

end NavierStokes.Nonuniqueness.Exact.November
