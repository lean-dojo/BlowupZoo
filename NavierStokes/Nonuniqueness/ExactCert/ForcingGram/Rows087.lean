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
# The rows `696` to `703` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `696` to `703` add to it?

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

* `forcingRowSums0697` to `forcingRowSums0704`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0697_check` to `forcingRowSums0704_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList087`, `forcingRows_check087`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `697`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0697 : ℕ :=
  computed_nat% (forcingRowSumsAt 697)

/-- The row of the node `697` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0697_check : forcingRowCheckAt 697 forcingRowSums0697 = true := by
  cega

/-- The stored value of the row of the node `698`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0698 : ℕ :=
  computed_nat% (forcingRowSumsAt 698)

/-- The row of the node `698` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0698_check : forcingRowCheckAt 698 forcingRowSums0698 = true := by
  cega

/-- The stored value of the row of the node `699`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0699 : ℕ :=
  computed_nat% (forcingRowSumsAt 699)

/-- The row of the node `699` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0699_check : forcingRowCheckAt 699 forcingRowSums0699 = true := by
  cega

/-- The stored value of the row of the node `700`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0700 : ℕ :=
  computed_nat% (forcingRowSumsAt 700)

/-- The row of the node `700` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0700_check : forcingRowCheckAt 700 forcingRowSums0700 = true := by
  cega

/-- The stored value of the row of the node `701`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0701 : ℕ :=
  computed_nat% (forcingRowSumsAt 701)

/-- The row of the node `701` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0701_check : forcingRowCheckAt 701 forcingRowSums0701 = true := by
  cega

/-- The stored value of the row of the node `702`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0702 : ℕ :=
  computed_nat% (forcingRowSumsAt 702)

/-- The row of the node `702` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0702_check : forcingRowCheckAt 702 forcingRowSums0702 = true := by
  cega

/-- The stored value of the row of the node `703`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0703 : ℕ :=
  computed_nat% (forcingRowSumsAt 703)

/-- The row of the node `703` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0703_check : forcingRowCheckAt 703 forcingRowSums0703 = true := by
  cega

/-- The stored value of the row of the node `704`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0704 : ℕ :=
  computed_nat% (forcingRowSumsAt 704)

/-- The row of the node `704` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0704_check : forcingRowCheckAt 704 forcingRowSums0704 = true := by
  cega

/-- The stored values of the rows `696` to `703`. -/
def forcingRowSumsList087 : List ℕ := [
  forcingRowSums0697, forcingRowSums0698, forcingRowSums0699, forcingRowSums0700,
  forcingRowSums0701, forcingRowSums0702, forcingRowSums0703, forcingRowSums0704]

/-- The rows `696` to `703` pass the kernel check with their stored values. -/
theorem forcingRows_check087 : ∀ r < 8,
    forcingRowCheckAt (696 + r + 1) (forcingRowSumsList087.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0697_check
  · exact forcingRowSums0698_check
  · exact forcingRowSums0699_check
  · exact forcingRowSums0700_check
  · exact forcingRowSums0701_check
  · exact forcingRowSums0702_check
  · exact forcingRowSums0703_check
  · exact forcingRowSums0704_check

end NavierStokes.Nonuniqueness.Exact.November
