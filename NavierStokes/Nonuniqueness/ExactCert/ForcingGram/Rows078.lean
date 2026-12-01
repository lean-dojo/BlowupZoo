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
# The rows `624` to `631` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `624` to `631` add to it?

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

* `forcingRowSums0625` to `forcingRowSums0632`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0625_check` to `forcingRowSums0632_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList078`, `forcingRows_check078`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `625`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0625 : ℕ :=
  computed_nat% (forcingRowSumsAt 625)

/-- The row of the node `625` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0625_check : forcingRowCheckAt 625 forcingRowSums0625 = true := by
  cega

/-- The stored value of the row of the node `626`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0626 : ℕ :=
  computed_nat% (forcingRowSumsAt 626)

/-- The row of the node `626` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0626_check : forcingRowCheckAt 626 forcingRowSums0626 = true := by
  cega

/-- The stored value of the row of the node `627`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0627 : ℕ :=
  computed_nat% (forcingRowSumsAt 627)

/-- The row of the node `627` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0627_check : forcingRowCheckAt 627 forcingRowSums0627 = true := by
  cega

/-- The stored value of the row of the node `628`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0628 : ℕ :=
  computed_nat% (forcingRowSumsAt 628)

/-- The row of the node `628` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0628_check : forcingRowCheckAt 628 forcingRowSums0628 = true := by
  cega

/-- The stored value of the row of the node `629`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0629 : ℕ :=
  computed_nat% (forcingRowSumsAt 629)

/-- The row of the node `629` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0629_check : forcingRowCheckAt 629 forcingRowSums0629 = true := by
  cega

/-- The stored value of the row of the node `630`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0630 : ℕ :=
  computed_nat% (forcingRowSumsAt 630)

/-- The row of the node `630` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0630_check : forcingRowCheckAt 630 forcingRowSums0630 = true := by
  cega

/-- The stored value of the row of the node `631`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0631 : ℕ :=
  computed_nat% (forcingRowSumsAt 631)

/-- The row of the node `631` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0631_check : forcingRowCheckAt 631 forcingRowSums0631 = true := by
  cega

/-- The stored value of the row of the node `632`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0632 : ℕ :=
  computed_nat% (forcingRowSumsAt 632)

/-- The row of the node `632` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0632_check : forcingRowCheckAt 632 forcingRowSums0632 = true := by
  cega

/-- The stored values of the rows `624` to `631`. -/
def forcingRowSumsList078 : List ℕ := [
  forcingRowSums0625, forcingRowSums0626, forcingRowSums0627, forcingRowSums0628,
  forcingRowSums0629, forcingRowSums0630, forcingRowSums0631, forcingRowSums0632]

/-- The rows `624` to `631` pass the kernel check with their stored values. -/
theorem forcingRows_check078 : ∀ r < 8,
    forcingRowCheckAt (624 + r + 1) (forcingRowSumsList078.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0625_check
  · exact forcingRowSums0626_check
  · exact forcingRowSums0627_check
  · exact forcingRowSums0628_check
  · exact forcingRowSums0629_check
  · exact forcingRowSums0630_check
  · exact forcingRowSums0631_check
  · exact forcingRowSums0632_check

end NavierStokes.Nonuniqueness.Exact.November
