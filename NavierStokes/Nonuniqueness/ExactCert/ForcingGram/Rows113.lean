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
# The rows `904` to `911` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `904` to `911` add to it?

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

* `forcingRowSums0905` to `forcingRowSums0912`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0905_check` to `forcingRowSums0912_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList113`, `forcingRows_check113`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `905`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0905 : ℕ :=
  computed_nat% (forcingRowSumsAt 905)

/-- The row of the node `905` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0905_check : forcingRowCheckAt 905 forcingRowSums0905 = true := by
  cega

/-- The stored value of the row of the node `906`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0906 : ℕ :=
  computed_nat% (forcingRowSumsAt 906)

/-- The row of the node `906` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0906_check : forcingRowCheckAt 906 forcingRowSums0906 = true := by
  cega

/-- The stored value of the row of the node `907`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0907 : ℕ :=
  computed_nat% (forcingRowSumsAt 907)

/-- The row of the node `907` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0907_check : forcingRowCheckAt 907 forcingRowSums0907 = true := by
  cega

/-- The stored value of the row of the node `908`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0908 : ℕ :=
  computed_nat% (forcingRowSumsAt 908)

/-- The row of the node `908` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0908_check : forcingRowCheckAt 908 forcingRowSums0908 = true := by
  cega

/-- The stored value of the row of the node `909`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0909 : ℕ :=
  computed_nat% (forcingRowSumsAt 909)

/-- The row of the node `909` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0909_check : forcingRowCheckAt 909 forcingRowSums0909 = true := by
  cega

/-- The stored value of the row of the node `910`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0910 : ℕ :=
  computed_nat% (forcingRowSumsAt 910)

/-- The row of the node `910` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0910_check : forcingRowCheckAt 910 forcingRowSums0910 = true := by
  cega

/-- The stored value of the row of the node `911`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0911 : ℕ :=
  computed_nat% (forcingRowSumsAt 911)

/-- The row of the node `911` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0911_check : forcingRowCheckAt 911 forcingRowSums0911 = true := by
  cega

/-- The stored value of the row of the node `912`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0912 : ℕ :=
  computed_nat% (forcingRowSumsAt 912)

/-- The row of the node `912` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0912_check : forcingRowCheckAt 912 forcingRowSums0912 = true := by
  cega

/-- The stored values of the rows `904` to `911`. -/
def forcingRowSumsList113 : List ℕ := [
  forcingRowSums0905, forcingRowSums0906, forcingRowSums0907, forcingRowSums0908,
  forcingRowSums0909, forcingRowSums0910, forcingRowSums0911, forcingRowSums0912]

/-- The rows `904` to `911` pass the kernel check with their stored values. -/
theorem forcingRows_check113 : ∀ r < 8,
    forcingRowCheckAt (904 + r + 1) (forcingRowSumsList113.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0905_check
  · exact forcingRowSums0906_check
  · exact forcingRowSums0907_check
  · exact forcingRowSums0908_check
  · exact forcingRowSums0909_check
  · exact forcingRowSums0910_check
  · exact forcingRowSums0911_check
  · exact forcingRowSums0912_check

end NavierStokes.Nonuniqueness.Exact.November
