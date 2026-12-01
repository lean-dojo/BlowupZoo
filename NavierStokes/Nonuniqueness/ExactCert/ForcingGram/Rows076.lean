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
# The rows `608` to `615` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `608` to `615` add to it?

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

* `forcingRowSums0609` to `forcingRowSums0616`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0609_check` to `forcingRowSums0616_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList076`, `forcingRows_check076`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `609`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0609 : ℕ :=
  computed_nat% (forcingRowSumsAt 609)

/-- The row of the node `609` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0609_check : forcingRowCheckAt 609 forcingRowSums0609 = true := by
  cega

/-- The stored value of the row of the node `610`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0610 : ℕ :=
  computed_nat% (forcingRowSumsAt 610)

/-- The row of the node `610` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0610_check : forcingRowCheckAt 610 forcingRowSums0610 = true := by
  cega

/-- The stored value of the row of the node `611`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0611 : ℕ :=
  computed_nat% (forcingRowSumsAt 611)

/-- The row of the node `611` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0611_check : forcingRowCheckAt 611 forcingRowSums0611 = true := by
  cega

/-- The stored value of the row of the node `612`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0612 : ℕ :=
  computed_nat% (forcingRowSumsAt 612)

/-- The row of the node `612` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0612_check : forcingRowCheckAt 612 forcingRowSums0612 = true := by
  cega

/-- The stored value of the row of the node `613`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0613 : ℕ :=
  computed_nat% (forcingRowSumsAt 613)

/-- The row of the node `613` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0613_check : forcingRowCheckAt 613 forcingRowSums0613 = true := by
  cega

/-- The stored value of the row of the node `614`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0614 : ℕ :=
  computed_nat% (forcingRowSumsAt 614)

/-- The row of the node `614` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0614_check : forcingRowCheckAt 614 forcingRowSums0614 = true := by
  cega

/-- The stored value of the row of the node `615`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0615 : ℕ :=
  computed_nat% (forcingRowSumsAt 615)

/-- The row of the node `615` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0615_check : forcingRowCheckAt 615 forcingRowSums0615 = true := by
  cega

/-- The stored value of the row of the node `616`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0616 : ℕ :=
  computed_nat% (forcingRowSumsAt 616)

/-- The row of the node `616` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0616_check : forcingRowCheckAt 616 forcingRowSums0616 = true := by
  cega

/-- The stored values of the rows `608` to `615`. -/
def forcingRowSumsList076 : List ℕ := [
  forcingRowSums0609, forcingRowSums0610, forcingRowSums0611, forcingRowSums0612,
  forcingRowSums0613, forcingRowSums0614, forcingRowSums0615, forcingRowSums0616]

/-- The rows `608` to `615` pass the kernel check with their stored values. -/
theorem forcingRows_check076 : ∀ r < 8,
    forcingRowCheckAt (608 + r + 1) (forcingRowSumsList076.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0609_check
  · exact forcingRowSums0610_check
  · exact forcingRowSums0611_check
  · exact forcingRowSums0612_check
  · exact forcingRowSums0613_check
  · exact forcingRowSums0614_check
  · exact forcingRowSums0615_check
  · exact forcingRowSums0616_check

end NavierStokes.Nonuniqueness.Exact.November
