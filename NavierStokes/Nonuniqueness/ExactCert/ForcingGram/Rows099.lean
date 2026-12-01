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
# The rows `792` to `799` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `792` to `799` add to it?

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

* `forcingRowSums0793` to `forcingRowSums0800`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0793_check` to `forcingRowSums0800_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList099`, `forcingRows_check099`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `793`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0793 : ℕ :=
  computed_nat% (forcingRowSumsAt 793)

/-- The row of the node `793` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0793_check : forcingRowCheckAt 793 forcingRowSums0793 = true := by
  cega

/-- The stored value of the row of the node `794`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0794 : ℕ :=
  computed_nat% (forcingRowSumsAt 794)

/-- The row of the node `794` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0794_check : forcingRowCheckAt 794 forcingRowSums0794 = true := by
  cega

/-- The stored value of the row of the node `795`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0795 : ℕ :=
  computed_nat% (forcingRowSumsAt 795)

/-- The row of the node `795` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0795_check : forcingRowCheckAt 795 forcingRowSums0795 = true := by
  cega

/-- The stored value of the row of the node `796`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0796 : ℕ :=
  computed_nat% (forcingRowSumsAt 796)

/-- The row of the node `796` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0796_check : forcingRowCheckAt 796 forcingRowSums0796 = true := by
  cega

/-- The stored value of the row of the node `797`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0797 : ℕ :=
  computed_nat% (forcingRowSumsAt 797)

/-- The row of the node `797` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0797_check : forcingRowCheckAt 797 forcingRowSums0797 = true := by
  cega

/-- The stored value of the row of the node `798`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0798 : ℕ :=
  computed_nat% (forcingRowSumsAt 798)

/-- The row of the node `798` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0798_check : forcingRowCheckAt 798 forcingRowSums0798 = true := by
  cega

/-- The stored value of the row of the node `799`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0799 : ℕ :=
  computed_nat% (forcingRowSumsAt 799)

/-- The row of the node `799` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0799_check : forcingRowCheckAt 799 forcingRowSums0799 = true := by
  cega

/-- The stored value of the row of the node `800`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0800 : ℕ :=
  computed_nat% (forcingRowSumsAt 800)

/-- The row of the node `800` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0800_check : forcingRowCheckAt 800 forcingRowSums0800 = true := by
  cega

/-- The stored values of the rows `792` to `799`. -/
def forcingRowSumsList099 : List ℕ := [
  forcingRowSums0793, forcingRowSums0794, forcingRowSums0795, forcingRowSums0796,
  forcingRowSums0797, forcingRowSums0798, forcingRowSums0799, forcingRowSums0800]

/-- The rows `792` to `799` pass the kernel check with their stored values. -/
theorem forcingRows_check099 : ∀ r < 8,
    forcingRowCheckAt (792 + r + 1) (forcingRowSumsList099.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0793_check
  · exact forcingRowSums0794_check
  · exact forcingRowSums0795_check
  · exact forcingRowSums0796_check
  · exact forcingRowSums0797_check
  · exact forcingRowSums0798_check
  · exact forcingRowSums0799_check
  · exact forcingRowSums0800_check

end NavierStokes.Nonuniqueness.Exact.November
