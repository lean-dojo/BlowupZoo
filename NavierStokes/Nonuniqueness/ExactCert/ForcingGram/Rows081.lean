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
# The rows `648` to `655` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `648` to `655` add to it?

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

* `forcingRowSums0649` to `forcingRowSums0656`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0649_check` to `forcingRowSums0656_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList081`, `forcingRows_check081`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `649`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0649 : ℕ :=
  computed_nat% (forcingRowSumsAt 649)

/-- The row of the node `649` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0649_check : forcingRowCheckAt 649 forcingRowSums0649 = true := by
  cega

/-- The stored value of the row of the node `650`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0650 : ℕ :=
  computed_nat% (forcingRowSumsAt 650)

/-- The row of the node `650` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0650_check : forcingRowCheckAt 650 forcingRowSums0650 = true := by
  cega

/-- The stored value of the row of the node `651`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0651 : ℕ :=
  computed_nat% (forcingRowSumsAt 651)

/-- The row of the node `651` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0651_check : forcingRowCheckAt 651 forcingRowSums0651 = true := by
  cega

/-- The stored value of the row of the node `652`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0652 : ℕ :=
  computed_nat% (forcingRowSumsAt 652)

/-- The row of the node `652` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0652_check : forcingRowCheckAt 652 forcingRowSums0652 = true := by
  cega

/-- The stored value of the row of the node `653`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0653 : ℕ :=
  computed_nat% (forcingRowSumsAt 653)

/-- The row of the node `653` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0653_check : forcingRowCheckAt 653 forcingRowSums0653 = true := by
  cega

/-- The stored value of the row of the node `654`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0654 : ℕ :=
  computed_nat% (forcingRowSumsAt 654)

/-- The row of the node `654` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0654_check : forcingRowCheckAt 654 forcingRowSums0654 = true := by
  cega

/-- The stored value of the row of the node `655`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0655 : ℕ :=
  computed_nat% (forcingRowSumsAt 655)

/-- The row of the node `655` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0655_check : forcingRowCheckAt 655 forcingRowSums0655 = true := by
  cega

/-- The stored value of the row of the node `656`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0656 : ℕ :=
  computed_nat% (forcingRowSumsAt 656)

/-- The row of the node `656` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0656_check : forcingRowCheckAt 656 forcingRowSums0656 = true := by
  cega

/-- The stored values of the rows `648` to `655`. -/
def forcingRowSumsList081 : List ℕ := [
  forcingRowSums0649, forcingRowSums0650, forcingRowSums0651, forcingRowSums0652,
  forcingRowSums0653, forcingRowSums0654, forcingRowSums0655, forcingRowSums0656]

/-- The rows `648` to `655` pass the kernel check with their stored values. -/
theorem forcingRows_check081 : ∀ r < 8,
    forcingRowCheckAt (648 + r + 1) (forcingRowSumsList081.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0649_check
  · exact forcingRowSums0650_check
  · exact forcingRowSums0651_check
  · exact forcingRowSums0652_check
  · exact forcingRowSums0653_check
  · exact forcingRowSums0654_check
  · exact forcingRowSums0655_check
  · exact forcingRowSums0656_check

end NavierStokes.Nonuniqueness.Exact.November
