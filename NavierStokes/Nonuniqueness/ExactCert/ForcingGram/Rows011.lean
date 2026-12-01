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
# The rows `88` to `95` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `88` to `95` add to it?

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

* `forcingRowSums0089` to `forcingRowSums0096`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0089_check` to `forcingRowSums0096_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList011`, `forcingRows_check011`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `89`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0089 : ℕ :=
  computed_nat% (forcingRowSumsAt 89)

/-- The row of the node `89` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0089_check : forcingRowCheckAt 89 forcingRowSums0089 = true := by
  cega

/-- The stored value of the row of the node `90`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0090 : ℕ :=
  computed_nat% (forcingRowSumsAt 90)

/-- The row of the node `90` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0090_check : forcingRowCheckAt 90 forcingRowSums0090 = true := by
  cega

/-- The stored value of the row of the node `91`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0091 : ℕ :=
  computed_nat% (forcingRowSumsAt 91)

/-- The row of the node `91` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0091_check : forcingRowCheckAt 91 forcingRowSums0091 = true := by
  cega

/-- The stored value of the row of the node `92`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0092 : ℕ :=
  computed_nat% (forcingRowSumsAt 92)

/-- The row of the node `92` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0092_check : forcingRowCheckAt 92 forcingRowSums0092 = true := by
  cega

/-- The stored value of the row of the node `93`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0093 : ℕ :=
  computed_nat% (forcingRowSumsAt 93)

/-- The row of the node `93` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0093_check : forcingRowCheckAt 93 forcingRowSums0093 = true := by
  cega

/-- The stored value of the row of the node `94`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0094 : ℕ :=
  computed_nat% (forcingRowSumsAt 94)

/-- The row of the node `94` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0094_check : forcingRowCheckAt 94 forcingRowSums0094 = true := by
  cega

/-- The stored value of the row of the node `95`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0095 : ℕ :=
  computed_nat% (forcingRowSumsAt 95)

/-- The row of the node `95` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0095_check : forcingRowCheckAt 95 forcingRowSums0095 = true := by
  cega

/-- The stored value of the row of the node `96`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0096 : ℕ :=
  computed_nat% (forcingRowSumsAt 96)

/-- The row of the node `96` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0096_check : forcingRowCheckAt 96 forcingRowSums0096 = true := by
  cega

/-- The stored values of the rows `88` to `95`. -/
def forcingRowSumsList011 : List ℕ := [
  forcingRowSums0089, forcingRowSums0090, forcingRowSums0091, forcingRowSums0092,
  forcingRowSums0093, forcingRowSums0094, forcingRowSums0095, forcingRowSums0096]

/-- The rows `88` to `95` pass the kernel check with their stored values. -/
theorem forcingRows_check011 : ∀ r < 8,
    forcingRowCheckAt (88 + r + 1) (forcingRowSumsList011.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0089_check
  · exact forcingRowSums0090_check
  · exact forcingRowSums0091_check
  · exact forcingRowSums0092_check
  · exact forcingRowSums0093_check
  · exact forcingRowSums0094_check
  · exact forcingRowSums0095_check
  · exact forcingRowSums0096_check

end NavierStokes.Nonuniqueness.Exact.November
