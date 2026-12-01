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
# The rows `776` to `783` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `776` to `783` add to it?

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

* `forcingRowSums0777` to `forcingRowSums0784`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0777_check` to `forcingRowSums0784_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList097`, `forcingRows_check097`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `777`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0777 : ℕ :=
  computed_nat% (forcingRowSumsAt 777)

/-- The row of the node `777` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0777_check : forcingRowCheckAt 777 forcingRowSums0777 = true := by
  cega

/-- The stored value of the row of the node `778`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0778 : ℕ :=
  computed_nat% (forcingRowSumsAt 778)

/-- The row of the node `778` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0778_check : forcingRowCheckAt 778 forcingRowSums0778 = true := by
  cega

/-- The stored value of the row of the node `779`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0779 : ℕ :=
  computed_nat% (forcingRowSumsAt 779)

/-- The row of the node `779` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0779_check : forcingRowCheckAt 779 forcingRowSums0779 = true := by
  cega

/-- The stored value of the row of the node `780`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0780 : ℕ :=
  computed_nat% (forcingRowSumsAt 780)

/-- The row of the node `780` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0780_check : forcingRowCheckAt 780 forcingRowSums0780 = true := by
  cega

/-- The stored value of the row of the node `781`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0781 : ℕ :=
  computed_nat% (forcingRowSumsAt 781)

/-- The row of the node `781` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0781_check : forcingRowCheckAt 781 forcingRowSums0781 = true := by
  cega

/-- The stored value of the row of the node `782`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0782 : ℕ :=
  computed_nat% (forcingRowSumsAt 782)

/-- The row of the node `782` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0782_check : forcingRowCheckAt 782 forcingRowSums0782 = true := by
  cega

/-- The stored value of the row of the node `783`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0783 : ℕ :=
  computed_nat% (forcingRowSumsAt 783)

/-- The row of the node `783` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0783_check : forcingRowCheckAt 783 forcingRowSums0783 = true := by
  cega

/-- The stored value of the row of the node `784`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0784 : ℕ :=
  computed_nat% (forcingRowSumsAt 784)

/-- The row of the node `784` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0784_check : forcingRowCheckAt 784 forcingRowSums0784 = true := by
  cega

/-- The stored values of the rows `776` to `783`. -/
def forcingRowSumsList097 : List ℕ := [
  forcingRowSums0777, forcingRowSums0778, forcingRowSums0779, forcingRowSums0780,
  forcingRowSums0781, forcingRowSums0782, forcingRowSums0783, forcingRowSums0784]

/-- The rows `776` to `783` pass the kernel check with their stored values. -/
theorem forcingRows_check097 : ∀ r < 8,
    forcingRowCheckAt (776 + r + 1) (forcingRowSumsList097.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0777_check
  · exact forcingRowSums0778_check
  · exact forcingRowSums0779_check
  · exact forcingRowSums0780_check
  · exact forcingRowSums0781_check
  · exact forcingRowSums0782_check
  · exact forcingRowSums0783_check
  · exact forcingRowSums0784_check

end NavierStokes.Nonuniqueness.Exact.November
