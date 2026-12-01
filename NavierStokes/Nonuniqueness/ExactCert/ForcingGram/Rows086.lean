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
# The rows `688` to `695` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `688` to `695` add to it?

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

* `forcingRowSums0689` to `forcingRowSums0696`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0689_check` to `forcingRowSums0696_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList086`, `forcingRows_check086`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `689`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0689 : ℕ :=
  computed_nat% (forcingRowSumsAt 689)

/-- The row of the node `689` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0689_check : forcingRowCheckAt 689 forcingRowSums0689 = true := by
  cega

/-- The stored value of the row of the node `690`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0690 : ℕ :=
  computed_nat% (forcingRowSumsAt 690)

/-- The row of the node `690` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0690_check : forcingRowCheckAt 690 forcingRowSums0690 = true := by
  cega

/-- The stored value of the row of the node `691`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0691 : ℕ :=
  computed_nat% (forcingRowSumsAt 691)

/-- The row of the node `691` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0691_check : forcingRowCheckAt 691 forcingRowSums0691 = true := by
  cega

/-- The stored value of the row of the node `692`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0692 : ℕ :=
  computed_nat% (forcingRowSumsAt 692)

/-- The row of the node `692` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0692_check : forcingRowCheckAt 692 forcingRowSums0692 = true := by
  cega

/-- The stored value of the row of the node `693`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0693 : ℕ :=
  computed_nat% (forcingRowSumsAt 693)

/-- The row of the node `693` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0693_check : forcingRowCheckAt 693 forcingRowSums0693 = true := by
  cega

/-- The stored value of the row of the node `694`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0694 : ℕ :=
  computed_nat% (forcingRowSumsAt 694)

/-- The row of the node `694` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0694_check : forcingRowCheckAt 694 forcingRowSums0694 = true := by
  cega

/-- The stored value of the row of the node `695`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0695 : ℕ :=
  computed_nat% (forcingRowSumsAt 695)

/-- The row of the node `695` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0695_check : forcingRowCheckAt 695 forcingRowSums0695 = true := by
  cega

/-- The stored value of the row of the node `696`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0696 : ℕ :=
  computed_nat% (forcingRowSumsAt 696)

/-- The row of the node `696` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0696_check : forcingRowCheckAt 696 forcingRowSums0696 = true := by
  cega

/-- The stored values of the rows `688` to `695`. -/
def forcingRowSumsList086 : List ℕ := [
  forcingRowSums0689, forcingRowSums0690, forcingRowSums0691, forcingRowSums0692,
  forcingRowSums0693, forcingRowSums0694, forcingRowSums0695, forcingRowSums0696]

/-- The rows `688` to `695` pass the kernel check with their stored values. -/
theorem forcingRows_check086 : ∀ r < 8,
    forcingRowCheckAt (688 + r + 1) (forcingRowSumsList086.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0689_check
  · exact forcingRowSums0690_check
  · exact forcingRowSums0691_check
  · exact forcingRowSums0692_check
  · exact forcingRowSums0693_check
  · exact forcingRowSums0694_check
  · exact forcingRowSums0695_check
  · exact forcingRowSums0696_check

end NavierStokes.Nonuniqueness.Exact.November
