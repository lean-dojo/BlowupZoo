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
# The rows `544` to `551` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `544` to `551` add to it?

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

* `forcingRowSums0545` to `forcingRowSums0552`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0545_check` to `forcingRowSums0552_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList068`, `forcingRows_check068`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `545`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0545 : ℕ :=
  computed_nat% (forcingRowSumsAt 545)

/-- The row of the node `545` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0545_check : forcingRowCheckAt 545 forcingRowSums0545 = true := by
  cega

/-- The stored value of the row of the node `546`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0546 : ℕ :=
  computed_nat% (forcingRowSumsAt 546)

/-- The row of the node `546` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0546_check : forcingRowCheckAt 546 forcingRowSums0546 = true := by
  cega

/-- The stored value of the row of the node `547`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0547 : ℕ :=
  computed_nat% (forcingRowSumsAt 547)

/-- The row of the node `547` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0547_check : forcingRowCheckAt 547 forcingRowSums0547 = true := by
  cega

/-- The stored value of the row of the node `548`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0548 : ℕ :=
  computed_nat% (forcingRowSumsAt 548)

/-- The row of the node `548` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0548_check : forcingRowCheckAt 548 forcingRowSums0548 = true := by
  cega

/-- The stored value of the row of the node `549`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0549 : ℕ :=
  computed_nat% (forcingRowSumsAt 549)

/-- The row of the node `549` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0549_check : forcingRowCheckAt 549 forcingRowSums0549 = true := by
  cega

/-- The stored value of the row of the node `550`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0550 : ℕ :=
  computed_nat% (forcingRowSumsAt 550)

/-- The row of the node `550` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0550_check : forcingRowCheckAt 550 forcingRowSums0550 = true := by
  cega

/-- The stored value of the row of the node `551`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0551 : ℕ :=
  computed_nat% (forcingRowSumsAt 551)

/-- The row of the node `551` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0551_check : forcingRowCheckAt 551 forcingRowSums0551 = true := by
  cega

/-- The stored value of the row of the node `552`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0552 : ℕ :=
  computed_nat% (forcingRowSumsAt 552)

/-- The row of the node `552` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0552_check : forcingRowCheckAt 552 forcingRowSums0552 = true := by
  cega

/-- The stored values of the rows `544` to `551`. -/
def forcingRowSumsList068 : List ℕ := [
  forcingRowSums0545, forcingRowSums0546, forcingRowSums0547, forcingRowSums0548,
  forcingRowSums0549, forcingRowSums0550, forcingRowSums0551, forcingRowSums0552]

/-- The rows `544` to `551` pass the kernel check with their stored values. -/
theorem forcingRows_check068 : ∀ r < 8,
    forcingRowCheckAt (544 + r + 1) (forcingRowSumsList068.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0545_check
  · exact forcingRowSums0546_check
  · exact forcingRowSums0547_check
  · exact forcingRowSums0548_check
  · exact forcingRowSums0549_check
  · exact forcingRowSums0550_check
  · exact forcingRowSums0551_check
  · exact forcingRowSums0552_check

end NavierStokes.Nonuniqueness.Exact.November
