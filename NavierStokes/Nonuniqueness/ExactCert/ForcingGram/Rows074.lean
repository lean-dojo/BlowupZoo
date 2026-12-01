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
# The rows `592` to `599` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `592` to `599` add to it?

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

* `forcingRowSums0593` to `forcingRowSums0600`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0593_check` to `forcingRowSums0600_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList074`, `forcingRows_check074`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `593`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0593 : ℕ :=
  computed_nat% (forcingRowSumsAt 593)

/-- The row of the node `593` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0593_check : forcingRowCheckAt 593 forcingRowSums0593 = true := by
  cega

/-- The stored value of the row of the node `594`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0594 : ℕ :=
  computed_nat% (forcingRowSumsAt 594)

/-- The row of the node `594` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0594_check : forcingRowCheckAt 594 forcingRowSums0594 = true := by
  cega

/-- The stored value of the row of the node `595`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0595 : ℕ :=
  computed_nat% (forcingRowSumsAt 595)

/-- The row of the node `595` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0595_check : forcingRowCheckAt 595 forcingRowSums0595 = true := by
  cega

/-- The stored value of the row of the node `596`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0596 : ℕ :=
  computed_nat% (forcingRowSumsAt 596)

/-- The row of the node `596` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0596_check : forcingRowCheckAt 596 forcingRowSums0596 = true := by
  cega

/-- The stored value of the row of the node `597`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0597 : ℕ :=
  computed_nat% (forcingRowSumsAt 597)

/-- The row of the node `597` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0597_check : forcingRowCheckAt 597 forcingRowSums0597 = true := by
  cega

/-- The stored value of the row of the node `598`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0598 : ℕ :=
  computed_nat% (forcingRowSumsAt 598)

/-- The row of the node `598` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0598_check : forcingRowCheckAt 598 forcingRowSums0598 = true := by
  cega

/-- The stored value of the row of the node `599`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0599 : ℕ :=
  computed_nat% (forcingRowSumsAt 599)

/-- The row of the node `599` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0599_check : forcingRowCheckAt 599 forcingRowSums0599 = true := by
  cega

/-- The stored value of the row of the node `600`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0600 : ℕ :=
  computed_nat% (forcingRowSumsAt 600)

/-- The row of the node `600` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0600_check : forcingRowCheckAt 600 forcingRowSums0600 = true := by
  cega

/-- The stored values of the rows `592` to `599`. -/
def forcingRowSumsList074 : List ℕ := [
  forcingRowSums0593, forcingRowSums0594, forcingRowSums0595, forcingRowSums0596,
  forcingRowSums0597, forcingRowSums0598, forcingRowSums0599, forcingRowSums0600]

/-- The rows `592` to `599` pass the kernel check with their stored values. -/
theorem forcingRows_check074 : ∀ r < 8,
    forcingRowCheckAt (592 + r + 1) (forcingRowSumsList074.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0593_check
  · exact forcingRowSums0594_check
  · exact forcingRowSums0595_check
  · exact forcingRowSums0596_check
  · exact forcingRowSums0597_check
  · exact forcingRowSums0598_check
  · exact forcingRowSums0599_check
  · exact forcingRowSums0600_check

end NavierStokes.Nonuniqueness.Exact.November
