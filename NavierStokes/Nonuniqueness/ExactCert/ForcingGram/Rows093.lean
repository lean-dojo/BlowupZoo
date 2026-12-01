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
# The rows `744` to `751` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `744` to `751` add to it?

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

* `forcingRowSums0745` to `forcingRowSums0752`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0745_check` to `forcingRowSums0752_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList093`, `forcingRows_check093`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `745`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0745 : ℕ :=
  computed_nat% (forcingRowSumsAt 745)

/-- The row of the node `745` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0745_check : forcingRowCheckAt 745 forcingRowSums0745 = true := by
  cega

/-- The stored value of the row of the node `746`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0746 : ℕ :=
  computed_nat% (forcingRowSumsAt 746)

/-- The row of the node `746` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0746_check : forcingRowCheckAt 746 forcingRowSums0746 = true := by
  cega

/-- The stored value of the row of the node `747`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0747 : ℕ :=
  computed_nat% (forcingRowSumsAt 747)

/-- The row of the node `747` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0747_check : forcingRowCheckAt 747 forcingRowSums0747 = true := by
  cega

/-- The stored value of the row of the node `748`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0748 : ℕ :=
  computed_nat% (forcingRowSumsAt 748)

/-- The row of the node `748` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0748_check : forcingRowCheckAt 748 forcingRowSums0748 = true := by
  cega

/-- The stored value of the row of the node `749`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0749 : ℕ :=
  computed_nat% (forcingRowSumsAt 749)

/-- The row of the node `749` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0749_check : forcingRowCheckAt 749 forcingRowSums0749 = true := by
  cega

/-- The stored value of the row of the node `750`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0750 : ℕ :=
  computed_nat% (forcingRowSumsAt 750)

/-- The row of the node `750` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0750_check : forcingRowCheckAt 750 forcingRowSums0750 = true := by
  cega

/-- The stored value of the row of the node `751`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0751 : ℕ :=
  computed_nat% (forcingRowSumsAt 751)

/-- The row of the node `751` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0751_check : forcingRowCheckAt 751 forcingRowSums0751 = true := by
  cega

/-- The stored value of the row of the node `752`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0752 : ℕ :=
  computed_nat% (forcingRowSumsAt 752)

/-- The row of the node `752` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0752_check : forcingRowCheckAt 752 forcingRowSums0752 = true := by
  cega

/-- The stored values of the rows `744` to `751`. -/
def forcingRowSumsList093 : List ℕ := [
  forcingRowSums0745, forcingRowSums0746, forcingRowSums0747, forcingRowSums0748,
  forcingRowSums0749, forcingRowSums0750, forcingRowSums0751, forcingRowSums0752]

/-- The rows `744` to `751` pass the kernel check with their stored values. -/
theorem forcingRows_check093 : ∀ r < 8,
    forcingRowCheckAt (744 + r + 1) (forcingRowSumsList093.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0745_check
  · exact forcingRowSums0746_check
  · exact forcingRowSums0747_check
  · exact forcingRowSums0748_check
  · exact forcingRowSums0749_check
  · exact forcingRowSums0750_check
  · exact forcingRowSums0751_check
  · exact forcingRowSums0752_check

end NavierStokes.Nonuniqueness.Exact.November
