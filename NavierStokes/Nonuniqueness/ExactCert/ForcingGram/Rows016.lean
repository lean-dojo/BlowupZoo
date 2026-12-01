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
# The rows `128` to `135` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `128` to `135` add to it?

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

* `forcingRowSums0129` to `forcingRowSums0136`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0129_check` to `forcingRowSums0136_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList016`, `forcingRows_check016`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `129`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0129 : ℕ :=
  computed_nat% (forcingRowSumsAt 129)

/-- The row of the node `129` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0129_check : forcingRowCheckAt 129 forcingRowSums0129 = true := by
  cega

/-- The stored value of the row of the node `130`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0130 : ℕ :=
  computed_nat% (forcingRowSumsAt 130)

/-- The row of the node `130` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0130_check : forcingRowCheckAt 130 forcingRowSums0130 = true := by
  cega

/-- The stored value of the row of the node `131`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0131 : ℕ :=
  computed_nat% (forcingRowSumsAt 131)

/-- The row of the node `131` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0131_check : forcingRowCheckAt 131 forcingRowSums0131 = true := by
  cega

/-- The stored value of the row of the node `132`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0132 : ℕ :=
  computed_nat% (forcingRowSumsAt 132)

/-- The row of the node `132` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0132_check : forcingRowCheckAt 132 forcingRowSums0132 = true := by
  cega

/-- The stored value of the row of the node `133`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0133 : ℕ :=
  computed_nat% (forcingRowSumsAt 133)

/-- The row of the node `133` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0133_check : forcingRowCheckAt 133 forcingRowSums0133 = true := by
  cega

/-- The stored value of the row of the node `134`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0134 : ℕ :=
  computed_nat% (forcingRowSumsAt 134)

/-- The row of the node `134` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0134_check : forcingRowCheckAt 134 forcingRowSums0134 = true := by
  cega

/-- The stored value of the row of the node `135`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0135 : ℕ :=
  computed_nat% (forcingRowSumsAt 135)

/-- The row of the node `135` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0135_check : forcingRowCheckAt 135 forcingRowSums0135 = true := by
  cega

/-- The stored value of the row of the node `136`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0136 : ℕ :=
  computed_nat% (forcingRowSumsAt 136)

/-- The row of the node `136` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0136_check : forcingRowCheckAt 136 forcingRowSums0136 = true := by
  cega

/-- The stored values of the rows `128` to `135`. -/
def forcingRowSumsList016 : List ℕ := [
  forcingRowSums0129, forcingRowSums0130, forcingRowSums0131, forcingRowSums0132,
  forcingRowSums0133, forcingRowSums0134, forcingRowSums0135, forcingRowSums0136]

/-- The rows `128` to `135` pass the kernel check with their stored values. -/
theorem forcingRows_check016 : ∀ r < 8,
    forcingRowCheckAt (128 + r + 1) (forcingRowSumsList016.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0129_check
  · exact forcingRowSums0130_check
  · exact forcingRowSums0131_check
  · exact forcingRowSums0132_check
  · exact forcingRowSums0133_check
  · exact forcingRowSums0134_check
  · exact forcingRowSums0135_check
  · exact forcingRowSums0136_check

end NavierStokes.Nonuniqueness.Exact.November
