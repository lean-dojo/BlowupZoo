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
# The rows `152` to `159` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `152` to `159` add to it?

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

* `forcingRowSums0153` to `forcingRowSums0160`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0153_check` to `forcingRowSums0160_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList019`, `forcingRows_check019`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `153`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0153 : ℕ :=
  computed_nat% (forcingRowSumsAt 153)

/-- The row of the node `153` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0153_check : forcingRowCheckAt 153 forcingRowSums0153 = true := by
  cega

/-- The stored value of the row of the node `154`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0154 : ℕ :=
  computed_nat% (forcingRowSumsAt 154)

/-- The row of the node `154` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0154_check : forcingRowCheckAt 154 forcingRowSums0154 = true := by
  cega

/-- The stored value of the row of the node `155`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0155 : ℕ :=
  computed_nat% (forcingRowSumsAt 155)

/-- The row of the node `155` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0155_check : forcingRowCheckAt 155 forcingRowSums0155 = true := by
  cega

/-- The stored value of the row of the node `156`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0156 : ℕ :=
  computed_nat% (forcingRowSumsAt 156)

/-- The row of the node `156` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0156_check : forcingRowCheckAt 156 forcingRowSums0156 = true := by
  cega

/-- The stored value of the row of the node `157`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0157 : ℕ :=
  computed_nat% (forcingRowSumsAt 157)

/-- The row of the node `157` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0157_check : forcingRowCheckAt 157 forcingRowSums0157 = true := by
  cega

/-- The stored value of the row of the node `158`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0158 : ℕ :=
  computed_nat% (forcingRowSumsAt 158)

/-- The row of the node `158` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0158_check : forcingRowCheckAt 158 forcingRowSums0158 = true := by
  cega

/-- The stored value of the row of the node `159`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0159 : ℕ :=
  computed_nat% (forcingRowSumsAt 159)

/-- The row of the node `159` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0159_check : forcingRowCheckAt 159 forcingRowSums0159 = true := by
  cega

/-- The stored value of the row of the node `160`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0160 : ℕ :=
  computed_nat% (forcingRowSumsAt 160)

/-- The row of the node `160` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0160_check : forcingRowCheckAt 160 forcingRowSums0160 = true := by
  cega

/-- The stored values of the rows `152` to `159`. -/
def forcingRowSumsList019 : List ℕ := [
  forcingRowSums0153, forcingRowSums0154, forcingRowSums0155, forcingRowSums0156,
  forcingRowSums0157, forcingRowSums0158, forcingRowSums0159, forcingRowSums0160]

/-- The rows `152` to `159` pass the kernel check with their stored values. -/
theorem forcingRows_check019 : ∀ r < 8,
    forcingRowCheckAt (152 + r + 1) (forcingRowSumsList019.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0153_check
  · exact forcingRowSums0154_check
  · exact forcingRowSums0155_check
  · exact forcingRowSums0156_check
  · exact forcingRowSums0157_check
  · exact forcingRowSums0158_check
  · exact forcingRowSums0159_check
  · exact forcingRowSums0160_check

end NavierStokes.Nonuniqueness.Exact.November
