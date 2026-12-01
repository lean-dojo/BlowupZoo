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
# The rows `616` to `623` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `616` to `623` add to it?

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

* `forcingRowSums0617` to `forcingRowSums0624`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0617_check` to `forcingRowSums0624_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList077`, `forcingRows_check077`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `617`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0617 : ℕ :=
  computed_nat% (forcingRowSumsAt 617)

/-- The row of the node `617` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0617_check : forcingRowCheckAt 617 forcingRowSums0617 = true := by
  cega

/-- The stored value of the row of the node `618`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0618 : ℕ :=
  computed_nat% (forcingRowSumsAt 618)

/-- The row of the node `618` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0618_check : forcingRowCheckAt 618 forcingRowSums0618 = true := by
  cega

/-- The stored value of the row of the node `619`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0619 : ℕ :=
  computed_nat% (forcingRowSumsAt 619)

/-- The row of the node `619` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0619_check : forcingRowCheckAt 619 forcingRowSums0619 = true := by
  cega

/-- The stored value of the row of the node `620`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0620 : ℕ :=
  computed_nat% (forcingRowSumsAt 620)

/-- The row of the node `620` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0620_check : forcingRowCheckAt 620 forcingRowSums0620 = true := by
  cega

/-- The stored value of the row of the node `621`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0621 : ℕ :=
  computed_nat% (forcingRowSumsAt 621)

/-- The row of the node `621` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0621_check : forcingRowCheckAt 621 forcingRowSums0621 = true := by
  cega

/-- The stored value of the row of the node `622`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0622 : ℕ :=
  computed_nat% (forcingRowSumsAt 622)

/-- The row of the node `622` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0622_check : forcingRowCheckAt 622 forcingRowSums0622 = true := by
  cega

/-- The stored value of the row of the node `623`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0623 : ℕ :=
  computed_nat% (forcingRowSumsAt 623)

/-- The row of the node `623` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0623_check : forcingRowCheckAt 623 forcingRowSums0623 = true := by
  cega

/-- The stored value of the row of the node `624`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0624 : ℕ :=
  computed_nat% (forcingRowSumsAt 624)

/-- The row of the node `624` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0624_check : forcingRowCheckAt 624 forcingRowSums0624 = true := by
  cega

/-- The stored values of the rows `616` to `623`. -/
def forcingRowSumsList077 : List ℕ := [
  forcingRowSums0617, forcingRowSums0618, forcingRowSums0619, forcingRowSums0620,
  forcingRowSums0621, forcingRowSums0622, forcingRowSums0623, forcingRowSums0624]

/-- The rows `616` to `623` pass the kernel check with their stored values. -/
theorem forcingRows_check077 : ∀ r < 8,
    forcingRowCheckAt (616 + r + 1) (forcingRowSumsList077.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0617_check
  · exact forcingRowSums0618_check
  · exact forcingRowSums0619_check
  · exact forcingRowSums0620_check
  · exact forcingRowSums0621_check
  · exact forcingRowSums0622_check
  · exact forcingRowSums0623_check
  · exact forcingRowSums0624_check

end NavierStokes.Nonuniqueness.Exact.November
