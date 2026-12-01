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
# The rows `808` to `815` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `808` to `815` add to it?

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

* `forcingRowSums0809` to `forcingRowSums0816`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0809_check` to `forcingRowSums0816_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList101`, `forcingRows_check101`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `809`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0809 : ℕ :=
  computed_nat% (forcingRowSumsAt 809)

/-- The row of the node `809` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0809_check : forcingRowCheckAt 809 forcingRowSums0809 = true := by
  cega

/-- The stored value of the row of the node `810`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0810 : ℕ :=
  computed_nat% (forcingRowSumsAt 810)

/-- The row of the node `810` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0810_check : forcingRowCheckAt 810 forcingRowSums0810 = true := by
  cega

/-- The stored value of the row of the node `811`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0811 : ℕ :=
  computed_nat% (forcingRowSumsAt 811)

/-- The row of the node `811` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0811_check : forcingRowCheckAt 811 forcingRowSums0811 = true := by
  cega

/-- The stored value of the row of the node `812`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0812 : ℕ :=
  computed_nat% (forcingRowSumsAt 812)

/-- The row of the node `812` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0812_check : forcingRowCheckAt 812 forcingRowSums0812 = true := by
  cega

/-- The stored value of the row of the node `813`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0813 : ℕ :=
  computed_nat% (forcingRowSumsAt 813)

/-- The row of the node `813` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0813_check : forcingRowCheckAt 813 forcingRowSums0813 = true := by
  cega

/-- The stored value of the row of the node `814`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0814 : ℕ :=
  computed_nat% (forcingRowSumsAt 814)

/-- The row of the node `814` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0814_check : forcingRowCheckAt 814 forcingRowSums0814 = true := by
  cega

/-- The stored value of the row of the node `815`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0815 : ℕ :=
  computed_nat% (forcingRowSumsAt 815)

/-- The row of the node `815` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0815_check : forcingRowCheckAt 815 forcingRowSums0815 = true := by
  cega

/-- The stored value of the row of the node `816`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0816 : ℕ :=
  computed_nat% (forcingRowSumsAt 816)

/-- The row of the node `816` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0816_check : forcingRowCheckAt 816 forcingRowSums0816 = true := by
  cega

/-- The stored values of the rows `808` to `815`. -/
def forcingRowSumsList101 : List ℕ := [
  forcingRowSums0809, forcingRowSums0810, forcingRowSums0811, forcingRowSums0812,
  forcingRowSums0813, forcingRowSums0814, forcingRowSums0815, forcingRowSums0816]

/-- The rows `808` to `815` pass the kernel check with their stored values. -/
theorem forcingRows_check101 : ∀ r < 8,
    forcingRowCheckAt (808 + r + 1) (forcingRowSumsList101.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0809_check
  · exact forcingRowSums0810_check
  · exact forcingRowSums0811_check
  · exact forcingRowSums0812_check
  · exact forcingRowSums0813_check
  · exact forcingRowSums0814_check
  · exact forcingRowSums0815_check
  · exact forcingRowSums0816_check

end NavierStokes.Nonuniqueness.Exact.November
