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
# The rows `632` to `639` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `632` to `639` add to it?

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

* `forcingRowSums0633` to `forcingRowSums0640`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0633_check` to `forcingRowSums0640_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList079`, `forcingRows_check079`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `633`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0633 : ℕ :=
  computed_nat% (forcingRowSumsAt 633)

/-- The row of the node `633` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0633_check : forcingRowCheckAt 633 forcingRowSums0633 = true := by
  cega

/-- The stored value of the row of the node `634`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0634 : ℕ :=
  computed_nat% (forcingRowSumsAt 634)

/-- The row of the node `634` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0634_check : forcingRowCheckAt 634 forcingRowSums0634 = true := by
  cega

/-- The stored value of the row of the node `635`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0635 : ℕ :=
  computed_nat% (forcingRowSumsAt 635)

/-- The row of the node `635` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0635_check : forcingRowCheckAt 635 forcingRowSums0635 = true := by
  cega

/-- The stored value of the row of the node `636`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0636 : ℕ :=
  computed_nat% (forcingRowSumsAt 636)

/-- The row of the node `636` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0636_check : forcingRowCheckAt 636 forcingRowSums0636 = true := by
  cega

/-- The stored value of the row of the node `637`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0637 : ℕ :=
  computed_nat% (forcingRowSumsAt 637)

/-- The row of the node `637` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0637_check : forcingRowCheckAt 637 forcingRowSums0637 = true := by
  cega

/-- The stored value of the row of the node `638`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0638 : ℕ :=
  computed_nat% (forcingRowSumsAt 638)

/-- The row of the node `638` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0638_check : forcingRowCheckAt 638 forcingRowSums0638 = true := by
  cega

/-- The stored value of the row of the node `639`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0639 : ℕ :=
  computed_nat% (forcingRowSumsAt 639)

/-- The row of the node `639` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0639_check : forcingRowCheckAt 639 forcingRowSums0639 = true := by
  cega

/-- The stored value of the row of the node `640`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0640 : ℕ :=
  computed_nat% (forcingRowSumsAt 640)

/-- The row of the node `640` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0640_check : forcingRowCheckAt 640 forcingRowSums0640 = true := by
  cega

/-- The stored values of the rows `632` to `639`. -/
def forcingRowSumsList079 : List ℕ := [
  forcingRowSums0633, forcingRowSums0634, forcingRowSums0635, forcingRowSums0636,
  forcingRowSums0637, forcingRowSums0638, forcingRowSums0639, forcingRowSums0640]

/-- The rows `632` to `639` pass the kernel check with their stored values. -/
theorem forcingRows_check079 : ∀ r < 8,
    forcingRowCheckAt (632 + r + 1) (forcingRowSumsList079.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0633_check
  · exact forcingRowSums0634_check
  · exact forcingRowSums0635_check
  · exact forcingRowSums0636_check
  · exact forcingRowSums0637_check
  · exact forcingRowSums0638_check
  · exact forcingRowSums0639_check
  · exact forcingRowSums0640_check

end NavierStokes.Nonuniqueness.Exact.November
