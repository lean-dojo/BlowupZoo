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
# The rows `328` to `335` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `328` to `335` add to it?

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

* `forcingRowSums0329` to `forcingRowSums0336`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0329_check` to `forcingRowSums0336_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList041`, `forcingRows_check041`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `329`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0329 : ℕ :=
  computed_nat% (forcingRowSumsAt 329)

/-- The row of the node `329` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0329_check : forcingRowCheckAt 329 forcingRowSums0329 = true := by
  cega

/-- The stored value of the row of the node `330`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0330 : ℕ :=
  computed_nat% (forcingRowSumsAt 330)

/-- The row of the node `330` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0330_check : forcingRowCheckAt 330 forcingRowSums0330 = true := by
  cega

/-- The stored value of the row of the node `331`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0331 : ℕ :=
  computed_nat% (forcingRowSumsAt 331)

/-- The row of the node `331` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0331_check : forcingRowCheckAt 331 forcingRowSums0331 = true := by
  cega

/-- The stored value of the row of the node `332`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0332 : ℕ :=
  computed_nat% (forcingRowSumsAt 332)

/-- The row of the node `332` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0332_check : forcingRowCheckAt 332 forcingRowSums0332 = true := by
  cega

/-- The stored value of the row of the node `333`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0333 : ℕ :=
  computed_nat% (forcingRowSumsAt 333)

/-- The row of the node `333` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0333_check : forcingRowCheckAt 333 forcingRowSums0333 = true := by
  cega

/-- The stored value of the row of the node `334`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0334 : ℕ :=
  computed_nat% (forcingRowSumsAt 334)

/-- The row of the node `334` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0334_check : forcingRowCheckAt 334 forcingRowSums0334 = true := by
  cega

/-- The stored value of the row of the node `335`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0335 : ℕ :=
  computed_nat% (forcingRowSumsAt 335)

/-- The row of the node `335` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0335_check : forcingRowCheckAt 335 forcingRowSums0335 = true := by
  cega

/-- The stored value of the row of the node `336`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0336 : ℕ :=
  computed_nat% (forcingRowSumsAt 336)

/-- The row of the node `336` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0336_check : forcingRowCheckAt 336 forcingRowSums0336 = true := by
  cega

/-- The stored values of the rows `328` to `335`. -/
def forcingRowSumsList041 : List ℕ := [
  forcingRowSums0329, forcingRowSums0330, forcingRowSums0331, forcingRowSums0332,
  forcingRowSums0333, forcingRowSums0334, forcingRowSums0335, forcingRowSums0336]

/-- The rows `328` to `335` pass the kernel check with their stored values. -/
theorem forcingRows_check041 : ∀ r < 8,
    forcingRowCheckAt (328 + r + 1) (forcingRowSumsList041.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0329_check
  · exact forcingRowSums0330_check
  · exact forcingRowSums0331_check
  · exact forcingRowSums0332_check
  · exact forcingRowSums0333_check
  · exact forcingRowSums0334_check
  · exact forcingRowSums0335_check
  · exact forcingRowSums0336_check

end NavierStokes.Nonuniqueness.Exact.November
