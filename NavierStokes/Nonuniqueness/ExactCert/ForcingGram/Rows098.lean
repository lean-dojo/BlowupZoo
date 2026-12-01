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
# The rows `784` to `791` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `784` to `791` add to it?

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

* `forcingRowSums0785` to `forcingRowSums0792`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0785_check` to `forcingRowSums0792_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList098`, `forcingRows_check098`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `785`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0785 : ℕ :=
  computed_nat% (forcingRowSumsAt 785)

/-- The row of the node `785` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0785_check : forcingRowCheckAt 785 forcingRowSums0785 = true := by
  cega

/-- The stored value of the row of the node `786`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0786 : ℕ :=
  computed_nat% (forcingRowSumsAt 786)

/-- The row of the node `786` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0786_check : forcingRowCheckAt 786 forcingRowSums0786 = true := by
  cega

/-- The stored value of the row of the node `787`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0787 : ℕ :=
  computed_nat% (forcingRowSumsAt 787)

/-- The row of the node `787` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0787_check : forcingRowCheckAt 787 forcingRowSums0787 = true := by
  cega

/-- The stored value of the row of the node `788`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0788 : ℕ :=
  computed_nat% (forcingRowSumsAt 788)

/-- The row of the node `788` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0788_check : forcingRowCheckAt 788 forcingRowSums0788 = true := by
  cega

/-- The stored value of the row of the node `789`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0789 : ℕ :=
  computed_nat% (forcingRowSumsAt 789)

/-- The row of the node `789` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0789_check : forcingRowCheckAt 789 forcingRowSums0789 = true := by
  cega

/-- The stored value of the row of the node `790`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0790 : ℕ :=
  computed_nat% (forcingRowSumsAt 790)

/-- The row of the node `790` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0790_check : forcingRowCheckAt 790 forcingRowSums0790 = true := by
  cega

/-- The stored value of the row of the node `791`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0791 : ℕ :=
  computed_nat% (forcingRowSumsAt 791)

/-- The row of the node `791` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0791_check : forcingRowCheckAt 791 forcingRowSums0791 = true := by
  cega

/-- The stored value of the row of the node `792`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0792 : ℕ :=
  computed_nat% (forcingRowSumsAt 792)

/-- The row of the node `792` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0792_check : forcingRowCheckAt 792 forcingRowSums0792 = true := by
  cega

/-- The stored values of the rows `784` to `791`. -/
def forcingRowSumsList098 : List ℕ := [
  forcingRowSums0785, forcingRowSums0786, forcingRowSums0787, forcingRowSums0788,
  forcingRowSums0789, forcingRowSums0790, forcingRowSums0791, forcingRowSums0792]

/-- The rows `784` to `791` pass the kernel check with their stored values. -/
theorem forcingRows_check098 : ∀ r < 8,
    forcingRowCheckAt (784 + r + 1) (forcingRowSumsList098.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0785_check
  · exact forcingRowSums0786_check
  · exact forcingRowSums0787_check
  · exact forcingRowSums0788_check
  · exact forcingRowSums0789_check
  · exact forcingRowSums0790_check
  · exact forcingRowSums0791_check
  · exact forcingRowSums0792_check

end NavierStokes.Nonuniqueness.Exact.November
