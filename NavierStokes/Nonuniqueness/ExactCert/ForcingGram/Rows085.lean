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
# The rows `680` to `687` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `680` to `687` add to it?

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

* `forcingRowSums0681` to `forcingRowSums0688`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0681_check` to `forcingRowSums0688_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList085`, `forcingRows_check085`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `681`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0681 : ℕ :=
  computed_nat% (forcingRowSumsAt 681)

/-- The row of the node `681` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0681_check : forcingRowCheckAt 681 forcingRowSums0681 = true := by
  cega

/-- The stored value of the row of the node `682`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0682 : ℕ :=
  computed_nat% (forcingRowSumsAt 682)

/-- The row of the node `682` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0682_check : forcingRowCheckAt 682 forcingRowSums0682 = true := by
  cega

/-- The stored value of the row of the node `683`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0683 : ℕ :=
  computed_nat% (forcingRowSumsAt 683)

/-- The row of the node `683` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0683_check : forcingRowCheckAt 683 forcingRowSums0683 = true := by
  cega

/-- The stored value of the row of the node `684`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0684 : ℕ :=
  computed_nat% (forcingRowSumsAt 684)

/-- The row of the node `684` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0684_check : forcingRowCheckAt 684 forcingRowSums0684 = true := by
  cega

/-- The stored value of the row of the node `685`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0685 : ℕ :=
  computed_nat% (forcingRowSumsAt 685)

/-- The row of the node `685` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0685_check : forcingRowCheckAt 685 forcingRowSums0685 = true := by
  cega

/-- The stored value of the row of the node `686`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0686 : ℕ :=
  computed_nat% (forcingRowSumsAt 686)

/-- The row of the node `686` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0686_check : forcingRowCheckAt 686 forcingRowSums0686 = true := by
  cega

/-- The stored value of the row of the node `687`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0687 : ℕ :=
  computed_nat% (forcingRowSumsAt 687)

/-- The row of the node `687` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0687_check : forcingRowCheckAt 687 forcingRowSums0687 = true := by
  cega

/-- The stored value of the row of the node `688`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0688 : ℕ :=
  computed_nat% (forcingRowSumsAt 688)

/-- The row of the node `688` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0688_check : forcingRowCheckAt 688 forcingRowSums0688 = true := by
  cega

/-- The stored values of the rows `680` to `687`. -/
def forcingRowSumsList085 : List ℕ := [
  forcingRowSums0681, forcingRowSums0682, forcingRowSums0683, forcingRowSums0684,
  forcingRowSums0685, forcingRowSums0686, forcingRowSums0687, forcingRowSums0688]

/-- The rows `680` to `687` pass the kernel check with their stored values. -/
theorem forcingRows_check085 : ∀ r < 8,
    forcingRowCheckAt (680 + r + 1) (forcingRowSumsList085.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0681_check
  · exact forcingRowSums0682_check
  · exact forcingRowSums0683_check
  · exact forcingRowSums0684_check
  · exact forcingRowSums0685_check
  · exact forcingRowSums0686_check
  · exact forcingRowSums0687_check
  · exact forcingRowSums0688_check

end NavierStokes.Nonuniqueness.Exact.November
