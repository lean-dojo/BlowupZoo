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
# The rows `840` to `847` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `840` to `847` add to it?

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

* `forcingRowSums0841` to `forcingRowSums0848`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0841_check` to `forcingRowSums0848_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList105`, `forcingRows_check105`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `841`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0841 : ℕ :=
  computed_nat% (forcingRowSumsAt 841)

/-- The row of the node `841` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0841_check : forcingRowCheckAt 841 forcingRowSums0841 = true := by
  cega

/-- The stored value of the row of the node `842`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0842 : ℕ :=
  computed_nat% (forcingRowSumsAt 842)

/-- The row of the node `842` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0842_check : forcingRowCheckAt 842 forcingRowSums0842 = true := by
  cega

/-- The stored value of the row of the node `843`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0843 : ℕ :=
  computed_nat% (forcingRowSumsAt 843)

/-- The row of the node `843` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0843_check : forcingRowCheckAt 843 forcingRowSums0843 = true := by
  cega

/-- The stored value of the row of the node `844`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0844 : ℕ :=
  computed_nat% (forcingRowSumsAt 844)

/-- The row of the node `844` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0844_check : forcingRowCheckAt 844 forcingRowSums0844 = true := by
  cega

/-- The stored value of the row of the node `845`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0845 : ℕ :=
  computed_nat% (forcingRowSumsAt 845)

/-- The row of the node `845` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0845_check : forcingRowCheckAt 845 forcingRowSums0845 = true := by
  cega

/-- The stored value of the row of the node `846`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0846 : ℕ :=
  computed_nat% (forcingRowSumsAt 846)

/-- The row of the node `846` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0846_check : forcingRowCheckAt 846 forcingRowSums0846 = true := by
  cega

/-- The stored value of the row of the node `847`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0847 : ℕ :=
  computed_nat% (forcingRowSumsAt 847)

/-- The row of the node `847` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0847_check : forcingRowCheckAt 847 forcingRowSums0847 = true := by
  cega

/-- The stored value of the row of the node `848`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0848 : ℕ :=
  computed_nat% (forcingRowSumsAt 848)

/-- The row of the node `848` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0848_check : forcingRowCheckAt 848 forcingRowSums0848 = true := by
  cega

/-- The stored values of the rows `840` to `847`. -/
def forcingRowSumsList105 : List ℕ := [
  forcingRowSums0841, forcingRowSums0842, forcingRowSums0843, forcingRowSums0844,
  forcingRowSums0845, forcingRowSums0846, forcingRowSums0847, forcingRowSums0848]

/-- The rows `840` to `847` pass the kernel check with their stored values. -/
theorem forcingRows_check105 : ∀ r < 8,
    forcingRowCheckAt (840 + r + 1) (forcingRowSumsList105.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0841_check
  · exact forcingRowSums0842_check
  · exact forcingRowSums0843_check
  · exact forcingRowSums0844_check
  · exact forcingRowSums0845_check
  · exact forcingRowSums0846_check
  · exact forcingRowSums0847_check
  · exact forcingRowSums0848_check

end NavierStokes.Nonuniqueness.Exact.November
