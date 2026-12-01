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
# The rows `448` to `455` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `448` to `455` add to it?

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

* `forcingRowSums0449` to `forcingRowSums0456`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0449_check` to `forcingRowSums0456_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList056`, `forcingRows_check056`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `449`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0449 : ℕ :=
  computed_nat% (forcingRowSumsAt 449)

/-- The row of the node `449` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0449_check : forcingRowCheckAt 449 forcingRowSums0449 = true := by
  cega

/-- The stored value of the row of the node `450`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0450 : ℕ :=
  computed_nat% (forcingRowSumsAt 450)

/-- The row of the node `450` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0450_check : forcingRowCheckAt 450 forcingRowSums0450 = true := by
  cega

/-- The stored value of the row of the node `451`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0451 : ℕ :=
  computed_nat% (forcingRowSumsAt 451)

/-- The row of the node `451` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0451_check : forcingRowCheckAt 451 forcingRowSums0451 = true := by
  cega

/-- The stored value of the row of the node `452`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0452 : ℕ :=
  computed_nat% (forcingRowSumsAt 452)

/-- The row of the node `452` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0452_check : forcingRowCheckAt 452 forcingRowSums0452 = true := by
  cega

/-- The stored value of the row of the node `453`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0453 : ℕ :=
  computed_nat% (forcingRowSumsAt 453)

/-- The row of the node `453` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0453_check : forcingRowCheckAt 453 forcingRowSums0453 = true := by
  cega

/-- The stored value of the row of the node `454`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0454 : ℕ :=
  computed_nat% (forcingRowSumsAt 454)

/-- The row of the node `454` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0454_check : forcingRowCheckAt 454 forcingRowSums0454 = true := by
  cega

/-- The stored value of the row of the node `455`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0455 : ℕ :=
  computed_nat% (forcingRowSumsAt 455)

/-- The row of the node `455` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0455_check : forcingRowCheckAt 455 forcingRowSums0455 = true := by
  cega

/-- The stored value of the row of the node `456`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0456 : ℕ :=
  computed_nat% (forcingRowSumsAt 456)

/-- The row of the node `456` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0456_check : forcingRowCheckAt 456 forcingRowSums0456 = true := by
  cega

/-- The stored values of the rows `448` to `455`. -/
def forcingRowSumsList056 : List ℕ := [
  forcingRowSums0449, forcingRowSums0450, forcingRowSums0451, forcingRowSums0452,
  forcingRowSums0453, forcingRowSums0454, forcingRowSums0455, forcingRowSums0456]

/-- The rows `448` to `455` pass the kernel check with their stored values. -/
theorem forcingRows_check056 : ∀ r < 8,
    forcingRowCheckAt (448 + r + 1) (forcingRowSumsList056.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0449_check
  · exact forcingRowSums0450_check
  · exact forcingRowSums0451_check
  · exact forcingRowSums0452_check
  · exact forcingRowSums0453_check
  · exact forcingRowSums0454_check
  · exact forcingRowSums0455_check
  · exact forcingRowSums0456_check

end NavierStokes.Nonuniqueness.Exact.November
