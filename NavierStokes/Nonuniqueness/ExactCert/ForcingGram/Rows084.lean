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
# The rows `672` to `679` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `672` to `679` add to it?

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

* `forcingRowSums0673` to `forcingRowSums0680`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0673_check` to `forcingRowSums0680_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList084`, `forcingRows_check084`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `673`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0673 : ℕ :=
  computed_nat% (forcingRowSumsAt 673)

/-- The row of the node `673` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0673_check : forcingRowCheckAt 673 forcingRowSums0673 = true := by
  cega

/-- The stored value of the row of the node `674`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0674 : ℕ :=
  computed_nat% (forcingRowSumsAt 674)

/-- The row of the node `674` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0674_check : forcingRowCheckAt 674 forcingRowSums0674 = true := by
  cega

/-- The stored value of the row of the node `675`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0675 : ℕ :=
  computed_nat% (forcingRowSumsAt 675)

/-- The row of the node `675` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0675_check : forcingRowCheckAt 675 forcingRowSums0675 = true := by
  cega

/-- The stored value of the row of the node `676`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0676 : ℕ :=
  computed_nat% (forcingRowSumsAt 676)

/-- The row of the node `676` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0676_check : forcingRowCheckAt 676 forcingRowSums0676 = true := by
  cega

/-- The stored value of the row of the node `677`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0677 : ℕ :=
  computed_nat% (forcingRowSumsAt 677)

/-- The row of the node `677` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0677_check : forcingRowCheckAt 677 forcingRowSums0677 = true := by
  cega

/-- The stored value of the row of the node `678`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0678 : ℕ :=
  computed_nat% (forcingRowSumsAt 678)

/-- The row of the node `678` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0678_check : forcingRowCheckAt 678 forcingRowSums0678 = true := by
  cega

/-- The stored value of the row of the node `679`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0679 : ℕ :=
  computed_nat% (forcingRowSumsAt 679)

/-- The row of the node `679` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0679_check : forcingRowCheckAt 679 forcingRowSums0679 = true := by
  cega

/-- The stored value of the row of the node `680`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0680 : ℕ :=
  computed_nat% (forcingRowSumsAt 680)

/-- The row of the node `680` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0680_check : forcingRowCheckAt 680 forcingRowSums0680 = true := by
  cega

/-- The stored values of the rows `672` to `679`. -/
def forcingRowSumsList084 : List ℕ := [
  forcingRowSums0673, forcingRowSums0674, forcingRowSums0675, forcingRowSums0676,
  forcingRowSums0677, forcingRowSums0678, forcingRowSums0679, forcingRowSums0680]

/-- The rows `672` to `679` pass the kernel check with their stored values. -/
theorem forcingRows_check084 : ∀ r < 8,
    forcingRowCheckAt (672 + r + 1) (forcingRowSumsList084.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0673_check
  · exact forcingRowSums0674_check
  · exact forcingRowSums0675_check
  · exact forcingRowSums0676_check
  · exact forcingRowSums0677_check
  · exact forcingRowSums0678_check
  · exact forcingRowSums0679_check
  · exact forcingRowSums0680_check

end NavierStokes.Nonuniqueness.Exact.November
