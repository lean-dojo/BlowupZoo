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
# The rows `568` to `575` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `568` to `575` add to it?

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

* `forcingRowSums0569` to `forcingRowSums0576`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0569_check` to `forcingRowSums0576_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList071`, `forcingRows_check071`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `569`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0569 : ℕ :=
  computed_nat% (forcingRowSumsAt 569)

/-- The row of the node `569` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0569_check : forcingRowCheckAt 569 forcingRowSums0569 = true := by
  cega

/-- The stored value of the row of the node `570`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0570 : ℕ :=
  computed_nat% (forcingRowSumsAt 570)

/-- The row of the node `570` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0570_check : forcingRowCheckAt 570 forcingRowSums0570 = true := by
  cega

/-- The stored value of the row of the node `571`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0571 : ℕ :=
  computed_nat% (forcingRowSumsAt 571)

/-- The row of the node `571` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0571_check : forcingRowCheckAt 571 forcingRowSums0571 = true := by
  cega

/-- The stored value of the row of the node `572`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0572 : ℕ :=
  computed_nat% (forcingRowSumsAt 572)

/-- The row of the node `572` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0572_check : forcingRowCheckAt 572 forcingRowSums0572 = true := by
  cega

/-- The stored value of the row of the node `573`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0573 : ℕ :=
  computed_nat% (forcingRowSumsAt 573)

/-- The row of the node `573` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0573_check : forcingRowCheckAt 573 forcingRowSums0573 = true := by
  cega

/-- The stored value of the row of the node `574`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0574 : ℕ :=
  computed_nat% (forcingRowSumsAt 574)

/-- The row of the node `574` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0574_check : forcingRowCheckAt 574 forcingRowSums0574 = true := by
  cega

/-- The stored value of the row of the node `575`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0575 : ℕ :=
  computed_nat% (forcingRowSumsAt 575)

/-- The row of the node `575` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0575_check : forcingRowCheckAt 575 forcingRowSums0575 = true := by
  cega

/-- The stored value of the row of the node `576`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0576 : ℕ :=
  computed_nat% (forcingRowSumsAt 576)

/-- The row of the node `576` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0576_check : forcingRowCheckAt 576 forcingRowSums0576 = true := by
  cega

/-- The stored values of the rows `568` to `575`. -/
def forcingRowSumsList071 : List ℕ := [
  forcingRowSums0569, forcingRowSums0570, forcingRowSums0571, forcingRowSums0572,
  forcingRowSums0573, forcingRowSums0574, forcingRowSums0575, forcingRowSums0576]

/-- The rows `568` to `575` pass the kernel check with their stored values. -/
theorem forcingRows_check071 : ∀ r < 8,
    forcingRowCheckAt (568 + r + 1) (forcingRowSumsList071.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0569_check
  · exact forcingRowSums0570_check
  · exact forcingRowSums0571_check
  · exact forcingRowSums0572_check
  · exact forcingRowSums0573_check
  · exact forcingRowSums0574_check
  · exact forcingRowSums0575_check
  · exact forcingRowSums0576_check

end NavierStokes.Nonuniqueness.Exact.November
