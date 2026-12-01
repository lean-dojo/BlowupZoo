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
# The rows `96` to `103` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `96` to `103` add to it?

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

* `forcingRowSums0097` to `forcingRowSums0104`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0097_check` to `forcingRowSums0104_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList012`, `forcingRows_check012`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `97`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0097 : ℕ :=
  computed_nat% (forcingRowSumsAt 97)

/-- The row of the node `97` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0097_check : forcingRowCheckAt 97 forcingRowSums0097 = true := by
  cega

/-- The stored value of the row of the node `98`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0098 : ℕ :=
  computed_nat% (forcingRowSumsAt 98)

/-- The row of the node `98` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0098_check : forcingRowCheckAt 98 forcingRowSums0098 = true := by
  cega

/-- The stored value of the row of the node `99`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0099 : ℕ :=
  computed_nat% (forcingRowSumsAt 99)

/-- The row of the node `99` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0099_check : forcingRowCheckAt 99 forcingRowSums0099 = true := by
  cega

/-- The stored value of the row of the node `100`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0100 : ℕ :=
  computed_nat% (forcingRowSumsAt 100)

/-- The row of the node `100` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0100_check : forcingRowCheckAt 100 forcingRowSums0100 = true := by
  cega

/-- The stored value of the row of the node `101`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0101 : ℕ :=
  computed_nat% (forcingRowSumsAt 101)

/-- The row of the node `101` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0101_check : forcingRowCheckAt 101 forcingRowSums0101 = true := by
  cega

/-- The stored value of the row of the node `102`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0102 : ℕ :=
  computed_nat% (forcingRowSumsAt 102)

/-- The row of the node `102` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0102_check : forcingRowCheckAt 102 forcingRowSums0102 = true := by
  cega

/-- The stored value of the row of the node `103`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0103 : ℕ :=
  computed_nat% (forcingRowSumsAt 103)

/-- The row of the node `103` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0103_check : forcingRowCheckAt 103 forcingRowSums0103 = true := by
  cega

/-- The stored value of the row of the node `104`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0104 : ℕ :=
  computed_nat% (forcingRowSumsAt 104)

/-- The row of the node `104` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0104_check : forcingRowCheckAt 104 forcingRowSums0104 = true := by
  cega

/-- The stored values of the rows `96` to `103`. -/
def forcingRowSumsList012 : List ℕ := [
  forcingRowSums0097, forcingRowSums0098, forcingRowSums0099, forcingRowSums0100,
  forcingRowSums0101, forcingRowSums0102, forcingRowSums0103, forcingRowSums0104]

/-- The rows `96` to `103` pass the kernel check with their stored values. -/
theorem forcingRows_check012 : ∀ r < 8,
    forcingRowCheckAt (96 + r + 1) (forcingRowSumsList012.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0097_check
  · exact forcingRowSums0098_check
  · exact forcingRowSums0099_check
  · exact forcingRowSums0100_check
  · exact forcingRowSums0101_check
  · exact forcingRowSums0102_check
  · exact forcingRowSums0103_check
  · exact forcingRowSums0104_check

end NavierStokes.Nonuniqueness.Exact.November
