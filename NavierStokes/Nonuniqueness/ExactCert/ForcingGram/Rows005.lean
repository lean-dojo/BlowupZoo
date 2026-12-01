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
# The rows `40` to `47` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `40` to `47` add to it?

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

* `forcingRowSums0041` to `forcingRowSums0048`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0041_check` to `forcingRowSums0048_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList005`, `forcingRows_check005`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `41`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0041 : ℕ :=
  computed_nat% (forcingRowSumsAt 41)

/-- The row of the node `41` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0041_check : forcingRowCheckAt 41 forcingRowSums0041 = true := by
  cega

/-- The stored value of the row of the node `42`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0042 : ℕ :=
  computed_nat% (forcingRowSumsAt 42)

/-- The row of the node `42` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0042_check : forcingRowCheckAt 42 forcingRowSums0042 = true := by
  cega

/-- The stored value of the row of the node `43`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0043 : ℕ :=
  computed_nat% (forcingRowSumsAt 43)

/-- The row of the node `43` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0043_check : forcingRowCheckAt 43 forcingRowSums0043 = true := by
  cega

/-- The stored value of the row of the node `44`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0044 : ℕ :=
  computed_nat% (forcingRowSumsAt 44)

/-- The row of the node `44` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0044_check : forcingRowCheckAt 44 forcingRowSums0044 = true := by
  cega

/-- The stored value of the row of the node `45`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0045 : ℕ :=
  computed_nat% (forcingRowSumsAt 45)

/-- The row of the node `45` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0045_check : forcingRowCheckAt 45 forcingRowSums0045 = true := by
  cega

/-- The stored value of the row of the node `46`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0046 : ℕ :=
  computed_nat% (forcingRowSumsAt 46)

/-- The row of the node `46` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0046_check : forcingRowCheckAt 46 forcingRowSums0046 = true := by
  cega

/-- The stored value of the row of the node `47`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0047 : ℕ :=
  computed_nat% (forcingRowSumsAt 47)

/-- The row of the node `47` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0047_check : forcingRowCheckAt 47 forcingRowSums0047 = true := by
  cega

/-- The stored value of the row of the node `48`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0048 : ℕ :=
  computed_nat% (forcingRowSumsAt 48)

/-- The row of the node `48` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0048_check : forcingRowCheckAt 48 forcingRowSums0048 = true := by
  cega

/-- The stored values of the rows `40` to `47`. -/
def forcingRowSumsList005 : List ℕ := [
  forcingRowSums0041, forcingRowSums0042, forcingRowSums0043, forcingRowSums0044,
  forcingRowSums0045, forcingRowSums0046, forcingRowSums0047, forcingRowSums0048]

/-- The rows `40` to `47` pass the kernel check with their stored values. -/
theorem forcingRows_check005 : ∀ r < 8,
    forcingRowCheckAt (40 + r + 1) (forcingRowSumsList005.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0041_check
  · exact forcingRowSums0042_check
  · exact forcingRowSums0043_check
  · exact forcingRowSums0044_check
  · exact forcingRowSums0045_check
  · exact forcingRowSums0046_check
  · exact forcingRowSums0047_check
  · exact forcingRowSums0048_check

end NavierStokes.Nonuniqueness.Exact.November
