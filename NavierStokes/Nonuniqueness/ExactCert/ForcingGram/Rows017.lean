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
# The rows `136` to `143` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `136` to `143` add to it?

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

* `forcingRowSums0137` to `forcingRowSums0144`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0137_check` to `forcingRowSums0144_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList017`, `forcingRows_check017`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `137`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0137 : ℕ :=
  computed_nat% (forcingRowSumsAt 137)

/-- The row of the node `137` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0137_check : forcingRowCheckAt 137 forcingRowSums0137 = true := by
  cega

/-- The stored value of the row of the node `138`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0138 : ℕ :=
  computed_nat% (forcingRowSumsAt 138)

/-- The row of the node `138` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0138_check : forcingRowCheckAt 138 forcingRowSums0138 = true := by
  cega

/-- The stored value of the row of the node `139`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0139 : ℕ :=
  computed_nat% (forcingRowSumsAt 139)

/-- The row of the node `139` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0139_check : forcingRowCheckAt 139 forcingRowSums0139 = true := by
  cega

/-- The stored value of the row of the node `140`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0140 : ℕ :=
  computed_nat% (forcingRowSumsAt 140)

/-- The row of the node `140` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0140_check : forcingRowCheckAt 140 forcingRowSums0140 = true := by
  cega

/-- The stored value of the row of the node `141`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0141 : ℕ :=
  computed_nat% (forcingRowSumsAt 141)

/-- The row of the node `141` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0141_check : forcingRowCheckAt 141 forcingRowSums0141 = true := by
  cega

/-- The stored value of the row of the node `142`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0142 : ℕ :=
  computed_nat% (forcingRowSumsAt 142)

/-- The row of the node `142` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0142_check : forcingRowCheckAt 142 forcingRowSums0142 = true := by
  cega

/-- The stored value of the row of the node `143`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0143 : ℕ :=
  computed_nat% (forcingRowSumsAt 143)

/-- The row of the node `143` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0143_check : forcingRowCheckAt 143 forcingRowSums0143 = true := by
  cega

/-- The stored value of the row of the node `144`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0144 : ℕ :=
  computed_nat% (forcingRowSumsAt 144)

/-- The row of the node `144` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0144_check : forcingRowCheckAt 144 forcingRowSums0144 = true := by
  cega

/-- The stored values of the rows `136` to `143`. -/
def forcingRowSumsList017 : List ℕ := [
  forcingRowSums0137, forcingRowSums0138, forcingRowSums0139, forcingRowSums0140,
  forcingRowSums0141, forcingRowSums0142, forcingRowSums0143, forcingRowSums0144]

/-- The rows `136` to `143` pass the kernel check with their stored values. -/
theorem forcingRows_check017 : ∀ r < 8,
    forcingRowCheckAt (136 + r + 1) (forcingRowSumsList017.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0137_check
  · exact forcingRowSums0138_check
  · exact forcingRowSums0139_check
  · exact forcingRowSums0140_check
  · exact forcingRowSums0141_check
  · exact forcingRowSums0142_check
  · exact forcingRowSums0143_check
  · exact forcingRowSums0144_check

end NavierStokes.Nonuniqueness.Exact.November
