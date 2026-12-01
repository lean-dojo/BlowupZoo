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
# The rows `576` to `583` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `576` to `583` add to it?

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

* `forcingRowSums0577` to `forcingRowSums0584`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0577_check` to `forcingRowSums0584_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList072`, `forcingRows_check072`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `577`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0577 : ℕ :=
  computed_nat% (forcingRowSumsAt 577)

/-- The row of the node `577` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0577_check : forcingRowCheckAt 577 forcingRowSums0577 = true := by
  cega

/-- The stored value of the row of the node `578`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0578 : ℕ :=
  computed_nat% (forcingRowSumsAt 578)

/-- The row of the node `578` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0578_check : forcingRowCheckAt 578 forcingRowSums0578 = true := by
  cega

/-- The stored value of the row of the node `579`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0579 : ℕ :=
  computed_nat% (forcingRowSumsAt 579)

/-- The row of the node `579` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0579_check : forcingRowCheckAt 579 forcingRowSums0579 = true := by
  cega

/-- The stored value of the row of the node `580`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0580 : ℕ :=
  computed_nat% (forcingRowSumsAt 580)

/-- The row of the node `580` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0580_check : forcingRowCheckAt 580 forcingRowSums0580 = true := by
  cega

/-- The stored value of the row of the node `581`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0581 : ℕ :=
  computed_nat% (forcingRowSumsAt 581)

/-- The row of the node `581` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0581_check : forcingRowCheckAt 581 forcingRowSums0581 = true := by
  cega

/-- The stored value of the row of the node `582`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0582 : ℕ :=
  computed_nat% (forcingRowSumsAt 582)

/-- The row of the node `582` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0582_check : forcingRowCheckAt 582 forcingRowSums0582 = true := by
  cega

/-- The stored value of the row of the node `583`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0583 : ℕ :=
  computed_nat% (forcingRowSumsAt 583)

/-- The row of the node `583` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0583_check : forcingRowCheckAt 583 forcingRowSums0583 = true := by
  cega

/-- The stored value of the row of the node `584`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0584 : ℕ :=
  computed_nat% (forcingRowSumsAt 584)

/-- The row of the node `584` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0584_check : forcingRowCheckAt 584 forcingRowSums0584 = true := by
  cega

/-- The stored values of the rows `576` to `583`. -/
def forcingRowSumsList072 : List ℕ := [
  forcingRowSums0577, forcingRowSums0578, forcingRowSums0579, forcingRowSums0580,
  forcingRowSums0581, forcingRowSums0582, forcingRowSums0583, forcingRowSums0584]

/-- The rows `576` to `583` pass the kernel check with their stored values. -/
theorem forcingRows_check072 : ∀ r < 8,
    forcingRowCheckAt (576 + r + 1) (forcingRowSumsList072.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0577_check
  · exact forcingRowSums0578_check
  · exact forcingRowSums0579_check
  · exact forcingRowSums0580_check
  · exact forcingRowSums0581_check
  · exact forcingRowSums0582_check
  · exact forcingRowSums0583_check
  · exact forcingRowSums0584_check

end NavierStokes.Nonuniqueness.Exact.November
