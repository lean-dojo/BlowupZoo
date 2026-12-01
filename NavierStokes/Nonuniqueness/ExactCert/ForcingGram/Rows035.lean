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
# The rows `280` to `287` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `280` to `287` add to it?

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

* `forcingRowSums0281` to `forcingRowSums0288`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0281_check` to `forcingRowSums0288_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList035`, `forcingRows_check035`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `281`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0281 : ℕ :=
  computed_nat% (forcingRowSumsAt 281)

/-- The row of the node `281` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0281_check : forcingRowCheckAt 281 forcingRowSums0281 = true := by
  cega

/-- The stored value of the row of the node `282`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0282 : ℕ :=
  computed_nat% (forcingRowSumsAt 282)

/-- The row of the node `282` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0282_check : forcingRowCheckAt 282 forcingRowSums0282 = true := by
  cega

/-- The stored value of the row of the node `283`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0283 : ℕ :=
  computed_nat% (forcingRowSumsAt 283)

/-- The row of the node `283` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0283_check : forcingRowCheckAt 283 forcingRowSums0283 = true := by
  cega

/-- The stored value of the row of the node `284`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0284 : ℕ :=
  computed_nat% (forcingRowSumsAt 284)

/-- The row of the node `284` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0284_check : forcingRowCheckAt 284 forcingRowSums0284 = true := by
  cega

/-- The stored value of the row of the node `285`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0285 : ℕ :=
  computed_nat% (forcingRowSumsAt 285)

/-- The row of the node `285` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0285_check : forcingRowCheckAt 285 forcingRowSums0285 = true := by
  cega

/-- The stored value of the row of the node `286`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0286 : ℕ :=
  computed_nat% (forcingRowSumsAt 286)

/-- The row of the node `286` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0286_check : forcingRowCheckAt 286 forcingRowSums0286 = true := by
  cega

/-- The stored value of the row of the node `287`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0287 : ℕ :=
  computed_nat% (forcingRowSumsAt 287)

/-- The row of the node `287` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0287_check : forcingRowCheckAt 287 forcingRowSums0287 = true := by
  cega

/-- The stored value of the row of the node `288`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0288 : ℕ :=
  computed_nat% (forcingRowSumsAt 288)

/-- The row of the node `288` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0288_check : forcingRowCheckAt 288 forcingRowSums0288 = true := by
  cega

/-- The stored values of the rows `280` to `287`. -/
def forcingRowSumsList035 : List ℕ := [
  forcingRowSums0281, forcingRowSums0282, forcingRowSums0283, forcingRowSums0284,
  forcingRowSums0285, forcingRowSums0286, forcingRowSums0287, forcingRowSums0288]

/-- The rows `280` to `287` pass the kernel check with their stored values. -/
theorem forcingRows_check035 : ∀ r < 8,
    forcingRowCheckAt (280 + r + 1) (forcingRowSumsList035.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0281_check
  · exact forcingRowSums0282_check
  · exact forcingRowSums0283_check
  · exact forcingRowSums0284_check
  · exact forcingRowSums0285_check
  · exact forcingRowSums0286_check
  · exact forcingRowSums0287_check
  · exact forcingRowSums0288_check

end NavierStokes.Nonuniqueness.Exact.November
