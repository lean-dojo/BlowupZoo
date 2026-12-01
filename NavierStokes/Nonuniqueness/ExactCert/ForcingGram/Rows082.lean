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
# The rows `656` to `663` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `656` to `663` add to it?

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

* `forcingRowSums0657` to `forcingRowSums0664`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0657_check` to `forcingRowSums0664_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList082`, `forcingRows_check082`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `657`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0657 : ℕ :=
  computed_nat% (forcingRowSumsAt 657)

/-- The row of the node `657` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0657_check : forcingRowCheckAt 657 forcingRowSums0657 = true := by
  cega

/-- The stored value of the row of the node `658`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0658 : ℕ :=
  computed_nat% (forcingRowSumsAt 658)

/-- The row of the node `658` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0658_check : forcingRowCheckAt 658 forcingRowSums0658 = true := by
  cega

/-- The stored value of the row of the node `659`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0659 : ℕ :=
  computed_nat% (forcingRowSumsAt 659)

/-- The row of the node `659` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0659_check : forcingRowCheckAt 659 forcingRowSums0659 = true := by
  cega

/-- The stored value of the row of the node `660`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0660 : ℕ :=
  computed_nat% (forcingRowSumsAt 660)

/-- The row of the node `660` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0660_check : forcingRowCheckAt 660 forcingRowSums0660 = true := by
  cega

/-- The stored value of the row of the node `661`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0661 : ℕ :=
  computed_nat% (forcingRowSumsAt 661)

/-- The row of the node `661` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0661_check : forcingRowCheckAt 661 forcingRowSums0661 = true := by
  cega

/-- The stored value of the row of the node `662`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0662 : ℕ :=
  computed_nat% (forcingRowSumsAt 662)

/-- The row of the node `662` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0662_check : forcingRowCheckAt 662 forcingRowSums0662 = true := by
  cega

/-- The stored value of the row of the node `663`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0663 : ℕ :=
  computed_nat% (forcingRowSumsAt 663)

/-- The row of the node `663` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0663_check : forcingRowCheckAt 663 forcingRowSums0663 = true := by
  cega

/-- The stored value of the row of the node `664`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0664 : ℕ :=
  computed_nat% (forcingRowSumsAt 664)

/-- The row of the node `664` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0664_check : forcingRowCheckAt 664 forcingRowSums0664 = true := by
  cega

/-- The stored values of the rows `656` to `663`. -/
def forcingRowSumsList082 : List ℕ := [
  forcingRowSums0657, forcingRowSums0658, forcingRowSums0659, forcingRowSums0660,
  forcingRowSums0661, forcingRowSums0662, forcingRowSums0663, forcingRowSums0664]

/-- The rows `656` to `663` pass the kernel check with their stored values. -/
theorem forcingRows_check082 : ∀ r < 8,
    forcingRowCheckAt (656 + r + 1) (forcingRowSumsList082.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0657_check
  · exact forcingRowSums0658_check
  · exact forcingRowSums0659_check
  · exact forcingRowSums0660_check
  · exact forcingRowSums0661_check
  · exact forcingRowSums0662_check
  · exact forcingRowSums0663_check
  · exact forcingRowSums0664_check

end NavierStokes.Nonuniqueness.Exact.November
