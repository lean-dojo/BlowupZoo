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
# The rows `720` to `727` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `720` to `727` add to it?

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

* `forcingRowSums0721` to `forcingRowSums0728`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0721_check` to `forcingRowSums0728_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList090`, `forcingRows_check090`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `721`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0721 : ℕ :=
  computed_nat% (forcingRowSumsAt 721)

/-- The row of the node `721` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0721_check : forcingRowCheckAt 721 forcingRowSums0721 = true := by
  cega

/-- The stored value of the row of the node `722`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0722 : ℕ :=
  computed_nat% (forcingRowSumsAt 722)

/-- The row of the node `722` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0722_check : forcingRowCheckAt 722 forcingRowSums0722 = true := by
  cega

/-- The stored value of the row of the node `723`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0723 : ℕ :=
  computed_nat% (forcingRowSumsAt 723)

/-- The row of the node `723` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0723_check : forcingRowCheckAt 723 forcingRowSums0723 = true := by
  cega

/-- The stored value of the row of the node `724`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0724 : ℕ :=
  computed_nat% (forcingRowSumsAt 724)

/-- The row of the node `724` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0724_check : forcingRowCheckAt 724 forcingRowSums0724 = true := by
  cega

/-- The stored value of the row of the node `725`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0725 : ℕ :=
  computed_nat% (forcingRowSumsAt 725)

/-- The row of the node `725` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0725_check : forcingRowCheckAt 725 forcingRowSums0725 = true := by
  cega

/-- The stored value of the row of the node `726`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0726 : ℕ :=
  computed_nat% (forcingRowSumsAt 726)

/-- The row of the node `726` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0726_check : forcingRowCheckAt 726 forcingRowSums0726 = true := by
  cega

/-- The stored value of the row of the node `727`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0727 : ℕ :=
  computed_nat% (forcingRowSumsAt 727)

/-- The row of the node `727` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0727_check : forcingRowCheckAt 727 forcingRowSums0727 = true := by
  cega

/-- The stored value of the row of the node `728`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0728 : ℕ :=
  computed_nat% (forcingRowSumsAt 728)

/-- The row of the node `728` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0728_check : forcingRowCheckAt 728 forcingRowSums0728 = true := by
  cega

/-- The stored values of the rows `720` to `727`. -/
def forcingRowSumsList090 : List ℕ := [
  forcingRowSums0721, forcingRowSums0722, forcingRowSums0723, forcingRowSums0724,
  forcingRowSums0725, forcingRowSums0726, forcingRowSums0727, forcingRowSums0728]

/-- The rows `720` to `727` pass the kernel check with their stored values. -/
theorem forcingRows_check090 : ∀ r < 8,
    forcingRowCheckAt (720 + r + 1) (forcingRowSumsList090.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0721_check
  · exact forcingRowSums0722_check
  · exact forcingRowSums0723_check
  · exact forcingRowSums0724_check
  · exact forcingRowSums0725_check
  · exact forcingRowSums0726_check
  · exact forcingRowSums0727_check
  · exact forcingRowSums0728_check

end NavierStokes.Nonuniqueness.Exact.November
