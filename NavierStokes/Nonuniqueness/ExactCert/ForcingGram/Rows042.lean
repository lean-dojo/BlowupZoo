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
# The rows `336` to `343` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `336` to `343` add to it?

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

* `forcingRowSums0337` to `forcingRowSums0344`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0337_check` to `forcingRowSums0344_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList042`, `forcingRows_check042`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `337`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0337 : ℕ :=
  computed_nat% (forcingRowSumsAt 337)

/-- The row of the node `337` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0337_check : forcingRowCheckAt 337 forcingRowSums0337 = true := by
  cega

/-- The stored value of the row of the node `338`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0338 : ℕ :=
  computed_nat% (forcingRowSumsAt 338)

/-- The row of the node `338` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0338_check : forcingRowCheckAt 338 forcingRowSums0338 = true := by
  cega

/-- The stored value of the row of the node `339`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0339 : ℕ :=
  computed_nat% (forcingRowSumsAt 339)

/-- The row of the node `339` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0339_check : forcingRowCheckAt 339 forcingRowSums0339 = true := by
  cega

/-- The stored value of the row of the node `340`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0340 : ℕ :=
  computed_nat% (forcingRowSumsAt 340)

/-- The row of the node `340` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0340_check : forcingRowCheckAt 340 forcingRowSums0340 = true := by
  cega

/-- The stored value of the row of the node `341`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0341 : ℕ :=
  computed_nat% (forcingRowSumsAt 341)

/-- The row of the node `341` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0341_check : forcingRowCheckAt 341 forcingRowSums0341 = true := by
  cega

/-- The stored value of the row of the node `342`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0342 : ℕ :=
  computed_nat% (forcingRowSumsAt 342)

/-- The row of the node `342` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0342_check : forcingRowCheckAt 342 forcingRowSums0342 = true := by
  cega

/-- The stored value of the row of the node `343`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0343 : ℕ :=
  computed_nat% (forcingRowSumsAt 343)

/-- The row of the node `343` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0343_check : forcingRowCheckAt 343 forcingRowSums0343 = true := by
  cega

/-- The stored value of the row of the node `344`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0344 : ℕ :=
  computed_nat% (forcingRowSumsAt 344)

/-- The row of the node `344` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0344_check : forcingRowCheckAt 344 forcingRowSums0344 = true := by
  cega

/-- The stored values of the rows `336` to `343`. -/
def forcingRowSumsList042 : List ℕ := [
  forcingRowSums0337, forcingRowSums0338, forcingRowSums0339, forcingRowSums0340,
  forcingRowSums0341, forcingRowSums0342, forcingRowSums0343, forcingRowSums0344]

/-- The rows `336` to `343` pass the kernel check with their stored values. -/
theorem forcingRows_check042 : ∀ r < 8,
    forcingRowCheckAt (336 + r + 1) (forcingRowSumsList042.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0337_check
  · exact forcingRowSums0338_check
  · exact forcingRowSums0339_check
  · exact forcingRowSums0340_check
  · exact forcingRowSums0341_check
  · exact forcingRowSums0342_check
  · exact forcingRowSums0343_check
  · exact forcingRowSums0344_check

end NavierStokes.Nonuniqueness.Exact.November
