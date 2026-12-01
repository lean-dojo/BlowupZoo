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
# The rows `368` to `375` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `368` to `375` add to it?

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

* `forcingRowSums0369` to `forcingRowSums0376`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0369_check` to `forcingRowSums0376_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList046`, `forcingRows_check046`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `369`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0369 : ℕ :=
  computed_nat% (forcingRowSumsAt 369)

/-- The row of the node `369` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0369_check : forcingRowCheckAt 369 forcingRowSums0369 = true := by
  cega

/-- The stored value of the row of the node `370`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0370 : ℕ :=
  computed_nat% (forcingRowSumsAt 370)

/-- The row of the node `370` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0370_check : forcingRowCheckAt 370 forcingRowSums0370 = true := by
  cega

/-- The stored value of the row of the node `371`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0371 : ℕ :=
  computed_nat% (forcingRowSumsAt 371)

/-- The row of the node `371` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0371_check : forcingRowCheckAt 371 forcingRowSums0371 = true := by
  cega

/-- The stored value of the row of the node `372`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0372 : ℕ :=
  computed_nat% (forcingRowSumsAt 372)

/-- The row of the node `372` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0372_check : forcingRowCheckAt 372 forcingRowSums0372 = true := by
  cega

/-- The stored value of the row of the node `373`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0373 : ℕ :=
  computed_nat% (forcingRowSumsAt 373)

/-- The row of the node `373` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0373_check : forcingRowCheckAt 373 forcingRowSums0373 = true := by
  cega

/-- The stored value of the row of the node `374`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0374 : ℕ :=
  computed_nat% (forcingRowSumsAt 374)

/-- The row of the node `374` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0374_check : forcingRowCheckAt 374 forcingRowSums0374 = true := by
  cega

/-- The stored value of the row of the node `375`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0375 : ℕ :=
  computed_nat% (forcingRowSumsAt 375)

/-- The row of the node `375` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0375_check : forcingRowCheckAt 375 forcingRowSums0375 = true := by
  cega

/-- The stored value of the row of the node `376`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0376 : ℕ :=
  computed_nat% (forcingRowSumsAt 376)

/-- The row of the node `376` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0376_check : forcingRowCheckAt 376 forcingRowSums0376 = true := by
  cega

/-- The stored values of the rows `368` to `375`. -/
def forcingRowSumsList046 : List ℕ := [
  forcingRowSums0369, forcingRowSums0370, forcingRowSums0371, forcingRowSums0372,
  forcingRowSums0373, forcingRowSums0374, forcingRowSums0375, forcingRowSums0376]

/-- The rows `368` to `375` pass the kernel check with their stored values. -/
theorem forcingRows_check046 : ∀ r < 8,
    forcingRowCheckAt (368 + r + 1) (forcingRowSumsList046.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0369_check
  · exact forcingRowSums0370_check
  · exact forcingRowSums0371_check
  · exact forcingRowSums0372_check
  · exact forcingRowSums0373_check
  · exact forcingRowSums0374_check
  · exact forcingRowSums0375_check
  · exact forcingRowSums0376_check

end NavierStokes.Nonuniqueness.Exact.November
