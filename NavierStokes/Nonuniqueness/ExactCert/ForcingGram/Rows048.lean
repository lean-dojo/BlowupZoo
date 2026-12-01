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
# The rows `384` to `391` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `384` to `391` add to it?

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

* `forcingRowSums0385` to `forcingRowSums0392`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0385_check` to `forcingRowSums0392_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList048`, `forcingRows_check048`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `385`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0385 : ℕ :=
  computed_nat% (forcingRowSumsAt 385)

/-- The row of the node `385` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0385_check : forcingRowCheckAt 385 forcingRowSums0385 = true := by
  cega

/-- The stored value of the row of the node `386`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0386 : ℕ :=
  computed_nat% (forcingRowSumsAt 386)

/-- The row of the node `386` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0386_check : forcingRowCheckAt 386 forcingRowSums0386 = true := by
  cega

/-- The stored value of the row of the node `387`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0387 : ℕ :=
  computed_nat% (forcingRowSumsAt 387)

/-- The row of the node `387` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0387_check : forcingRowCheckAt 387 forcingRowSums0387 = true := by
  cega

/-- The stored value of the row of the node `388`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0388 : ℕ :=
  computed_nat% (forcingRowSumsAt 388)

/-- The row of the node `388` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0388_check : forcingRowCheckAt 388 forcingRowSums0388 = true := by
  cega

/-- The stored value of the row of the node `389`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0389 : ℕ :=
  computed_nat% (forcingRowSumsAt 389)

/-- The row of the node `389` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0389_check : forcingRowCheckAt 389 forcingRowSums0389 = true := by
  cega

/-- The stored value of the row of the node `390`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0390 : ℕ :=
  computed_nat% (forcingRowSumsAt 390)

/-- The row of the node `390` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0390_check : forcingRowCheckAt 390 forcingRowSums0390 = true := by
  cega

/-- The stored value of the row of the node `391`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0391 : ℕ :=
  computed_nat% (forcingRowSumsAt 391)

/-- The row of the node `391` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0391_check : forcingRowCheckAt 391 forcingRowSums0391 = true := by
  cega

/-- The stored value of the row of the node `392`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0392 : ℕ :=
  computed_nat% (forcingRowSumsAt 392)

/-- The row of the node `392` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0392_check : forcingRowCheckAt 392 forcingRowSums0392 = true := by
  cega

/-- The stored values of the rows `384` to `391`. -/
def forcingRowSumsList048 : List ℕ := [
  forcingRowSums0385, forcingRowSums0386, forcingRowSums0387, forcingRowSums0388,
  forcingRowSums0389, forcingRowSums0390, forcingRowSums0391, forcingRowSums0392]

/-- The rows `384` to `391` pass the kernel check with their stored values. -/
theorem forcingRows_check048 : ∀ r < 8,
    forcingRowCheckAt (384 + r + 1) (forcingRowSumsList048.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0385_check
  · exact forcingRowSums0386_check
  · exact forcingRowSums0387_check
  · exact forcingRowSums0388_check
  · exact forcingRowSums0389_check
  · exact forcingRowSums0390_check
  · exact forcingRowSums0391_check
  · exact forcingRowSums0392_check

end NavierStokes.Nonuniqueness.Exact.November
