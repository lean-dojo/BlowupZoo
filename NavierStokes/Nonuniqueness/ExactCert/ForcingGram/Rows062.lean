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
# The rows `496` to `503` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `496` to `503` add to it?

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

* `forcingRowSums0497` to `forcingRowSums0504`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0497_check` to `forcingRowSums0504_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList062`, `forcingRows_check062`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `497`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0497 : ℕ :=
  computed_nat% (forcingRowSumsAt 497)

/-- The row of the node `497` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0497_check : forcingRowCheckAt 497 forcingRowSums0497 = true := by
  cega

/-- The stored value of the row of the node `498`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0498 : ℕ :=
  computed_nat% (forcingRowSumsAt 498)

/-- The row of the node `498` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0498_check : forcingRowCheckAt 498 forcingRowSums0498 = true := by
  cega

/-- The stored value of the row of the node `499`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0499 : ℕ :=
  computed_nat% (forcingRowSumsAt 499)

/-- The row of the node `499` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0499_check : forcingRowCheckAt 499 forcingRowSums0499 = true := by
  cega

/-- The stored value of the row of the node `500`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0500 : ℕ :=
  computed_nat% (forcingRowSumsAt 500)

/-- The row of the node `500` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0500_check : forcingRowCheckAt 500 forcingRowSums0500 = true := by
  cega

/-- The stored value of the row of the node `501`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0501 : ℕ :=
  computed_nat% (forcingRowSumsAt 501)

/-- The row of the node `501` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0501_check : forcingRowCheckAt 501 forcingRowSums0501 = true := by
  cega

/-- The stored value of the row of the node `502`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0502 : ℕ :=
  computed_nat% (forcingRowSumsAt 502)

/-- The row of the node `502` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0502_check : forcingRowCheckAt 502 forcingRowSums0502 = true := by
  cega

/-- The stored value of the row of the node `503`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0503 : ℕ :=
  computed_nat% (forcingRowSumsAt 503)

/-- The row of the node `503` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0503_check : forcingRowCheckAt 503 forcingRowSums0503 = true := by
  cega

/-- The stored value of the row of the node `504`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0504 : ℕ :=
  computed_nat% (forcingRowSumsAt 504)

/-- The row of the node `504` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0504_check : forcingRowCheckAt 504 forcingRowSums0504 = true := by
  cega

/-- The stored values of the rows `496` to `503`. -/
def forcingRowSumsList062 : List ℕ := [
  forcingRowSums0497, forcingRowSums0498, forcingRowSums0499, forcingRowSums0500,
  forcingRowSums0501, forcingRowSums0502, forcingRowSums0503, forcingRowSums0504]

/-- The rows `496` to `503` pass the kernel check with their stored values. -/
theorem forcingRows_check062 : ∀ r < 8,
    forcingRowCheckAt (496 + r + 1) (forcingRowSumsList062.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0497_check
  · exact forcingRowSums0498_check
  · exact forcingRowSums0499_check
  · exact forcingRowSums0500_check
  · exact forcingRowSums0501_check
  · exact forcingRowSums0502_check
  · exact forcingRowSums0503_check
  · exact forcingRowSums0504_check

end NavierStokes.Nonuniqueness.Exact.November
