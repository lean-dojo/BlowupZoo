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
# The rows `760` to `767` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `760` to `767` add to it?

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

* `forcingRowSums0761` to `forcingRowSums0768`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0761_check` to `forcingRowSums0768_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList095`, `forcingRows_check095`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `761`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0761 : ℕ :=
  computed_nat% (forcingRowSumsAt 761)

/-- The row of the node `761` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0761_check : forcingRowCheckAt 761 forcingRowSums0761 = true := by
  cega

/-- The stored value of the row of the node `762`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0762 : ℕ :=
  computed_nat% (forcingRowSumsAt 762)

/-- The row of the node `762` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0762_check : forcingRowCheckAt 762 forcingRowSums0762 = true := by
  cega

/-- The stored value of the row of the node `763`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0763 : ℕ :=
  computed_nat% (forcingRowSumsAt 763)

/-- The row of the node `763` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0763_check : forcingRowCheckAt 763 forcingRowSums0763 = true := by
  cega

/-- The stored value of the row of the node `764`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0764 : ℕ :=
  computed_nat% (forcingRowSumsAt 764)

/-- The row of the node `764` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0764_check : forcingRowCheckAt 764 forcingRowSums0764 = true := by
  cega

/-- The stored value of the row of the node `765`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0765 : ℕ :=
  computed_nat% (forcingRowSumsAt 765)

/-- The row of the node `765` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0765_check : forcingRowCheckAt 765 forcingRowSums0765 = true := by
  cega

/-- The stored value of the row of the node `766`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0766 : ℕ :=
  computed_nat% (forcingRowSumsAt 766)

/-- The row of the node `766` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0766_check : forcingRowCheckAt 766 forcingRowSums0766 = true := by
  cega

/-- The stored value of the row of the node `767`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0767 : ℕ :=
  computed_nat% (forcingRowSumsAt 767)

/-- The row of the node `767` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0767_check : forcingRowCheckAt 767 forcingRowSums0767 = true := by
  cega

/-- The stored value of the row of the node `768`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0768 : ℕ :=
  computed_nat% (forcingRowSumsAt 768)

/-- The row of the node `768` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0768_check : forcingRowCheckAt 768 forcingRowSums0768 = true := by
  cega

/-- The stored values of the rows `760` to `767`. -/
def forcingRowSumsList095 : List ℕ := [
  forcingRowSums0761, forcingRowSums0762, forcingRowSums0763, forcingRowSums0764,
  forcingRowSums0765, forcingRowSums0766, forcingRowSums0767, forcingRowSums0768]

/-- The rows `760` to `767` pass the kernel check with their stored values. -/
theorem forcingRows_check095 : ∀ r < 8,
    forcingRowCheckAt (760 + r + 1) (forcingRowSumsList095.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0761_check
  · exact forcingRowSums0762_check
  · exact forcingRowSums0763_check
  · exact forcingRowSums0764_check
  · exact forcingRowSums0765_check
  · exact forcingRowSums0766_check
  · exact forcingRowSums0767_check
  · exact forcingRowSums0768_check

end NavierStokes.Nonuniqueness.Exact.November
