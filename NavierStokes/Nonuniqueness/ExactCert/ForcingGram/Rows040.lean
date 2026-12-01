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
# The rows `320` to `327` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `320` to `327` add to it?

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

* `forcingRowSums0321` to `forcingRowSums0328`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0321_check` to `forcingRowSums0328_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList040`, `forcingRows_check040`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `321`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0321 : ℕ :=
  computed_nat% (forcingRowSumsAt 321)

/-- The row of the node `321` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0321_check : forcingRowCheckAt 321 forcingRowSums0321 = true := by
  cega

/-- The stored value of the row of the node `322`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0322 : ℕ :=
  computed_nat% (forcingRowSumsAt 322)

/-- The row of the node `322` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0322_check : forcingRowCheckAt 322 forcingRowSums0322 = true := by
  cega

/-- The stored value of the row of the node `323`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0323 : ℕ :=
  computed_nat% (forcingRowSumsAt 323)

/-- The row of the node `323` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0323_check : forcingRowCheckAt 323 forcingRowSums0323 = true := by
  cega

/-- The stored value of the row of the node `324`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0324 : ℕ :=
  computed_nat% (forcingRowSumsAt 324)

/-- The row of the node `324` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0324_check : forcingRowCheckAt 324 forcingRowSums0324 = true := by
  cega

/-- The stored value of the row of the node `325`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0325 : ℕ :=
  computed_nat% (forcingRowSumsAt 325)

/-- The row of the node `325` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0325_check : forcingRowCheckAt 325 forcingRowSums0325 = true := by
  cega

/-- The stored value of the row of the node `326`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0326 : ℕ :=
  computed_nat% (forcingRowSumsAt 326)

/-- The row of the node `326` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0326_check : forcingRowCheckAt 326 forcingRowSums0326 = true := by
  cega

/-- The stored value of the row of the node `327`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0327 : ℕ :=
  computed_nat% (forcingRowSumsAt 327)

/-- The row of the node `327` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0327_check : forcingRowCheckAt 327 forcingRowSums0327 = true := by
  cega

/-- The stored value of the row of the node `328`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0328 : ℕ :=
  computed_nat% (forcingRowSumsAt 328)

/-- The row of the node `328` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0328_check : forcingRowCheckAt 328 forcingRowSums0328 = true := by
  cega

/-- The stored values of the rows `320` to `327`. -/
def forcingRowSumsList040 : List ℕ := [
  forcingRowSums0321, forcingRowSums0322, forcingRowSums0323, forcingRowSums0324,
  forcingRowSums0325, forcingRowSums0326, forcingRowSums0327, forcingRowSums0328]

/-- The rows `320` to `327` pass the kernel check with their stored values. -/
theorem forcingRows_check040 : ∀ r < 8,
    forcingRowCheckAt (320 + r + 1) (forcingRowSumsList040.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0321_check
  · exact forcingRowSums0322_check
  · exact forcingRowSums0323_check
  · exact forcingRowSums0324_check
  · exact forcingRowSums0325_check
  · exact forcingRowSums0326_check
  · exact forcingRowSums0327_check
  · exact forcingRowSums0328_check

end NavierStokes.Nonuniqueness.Exact.November
