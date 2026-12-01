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
# The rows `800` to `807` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `800` to `807` add to it?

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

* `forcingRowSums0801` to `forcingRowSums0808`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0801_check` to `forcingRowSums0808_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList100`, `forcingRows_check100`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `801`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0801 : ℕ :=
  computed_nat% (forcingRowSumsAt 801)

/-- The row of the node `801` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0801_check : forcingRowCheckAt 801 forcingRowSums0801 = true := by
  cega

/-- The stored value of the row of the node `802`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0802 : ℕ :=
  computed_nat% (forcingRowSumsAt 802)

/-- The row of the node `802` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0802_check : forcingRowCheckAt 802 forcingRowSums0802 = true := by
  cega

/-- The stored value of the row of the node `803`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0803 : ℕ :=
  computed_nat% (forcingRowSumsAt 803)

/-- The row of the node `803` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0803_check : forcingRowCheckAt 803 forcingRowSums0803 = true := by
  cega

/-- The stored value of the row of the node `804`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0804 : ℕ :=
  computed_nat% (forcingRowSumsAt 804)

/-- The row of the node `804` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0804_check : forcingRowCheckAt 804 forcingRowSums0804 = true := by
  cega

/-- The stored value of the row of the node `805`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0805 : ℕ :=
  computed_nat% (forcingRowSumsAt 805)

/-- The row of the node `805` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0805_check : forcingRowCheckAt 805 forcingRowSums0805 = true := by
  cega

/-- The stored value of the row of the node `806`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0806 : ℕ :=
  computed_nat% (forcingRowSumsAt 806)

/-- The row of the node `806` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0806_check : forcingRowCheckAt 806 forcingRowSums0806 = true := by
  cega

/-- The stored value of the row of the node `807`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0807 : ℕ :=
  computed_nat% (forcingRowSumsAt 807)

/-- The row of the node `807` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0807_check : forcingRowCheckAt 807 forcingRowSums0807 = true := by
  cega

/-- The stored value of the row of the node `808`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0808 : ℕ :=
  computed_nat% (forcingRowSumsAt 808)

/-- The row of the node `808` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0808_check : forcingRowCheckAt 808 forcingRowSums0808 = true := by
  cega

/-- The stored values of the rows `800` to `807`. -/
def forcingRowSumsList100 : List ℕ := [
  forcingRowSums0801, forcingRowSums0802, forcingRowSums0803, forcingRowSums0804,
  forcingRowSums0805, forcingRowSums0806, forcingRowSums0807, forcingRowSums0808]

/-- The rows `800` to `807` pass the kernel check with their stored values. -/
theorem forcingRows_check100 : ∀ r < 8,
    forcingRowCheckAt (800 + r + 1) (forcingRowSumsList100.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0801_check
  · exact forcingRowSums0802_check
  · exact forcingRowSums0803_check
  · exact forcingRowSums0804_check
  · exact forcingRowSums0805_check
  · exact forcingRowSums0806_check
  · exact forcingRowSums0807_check
  · exact forcingRowSums0808_check

end NavierStokes.Nonuniqueness.Exact.November
