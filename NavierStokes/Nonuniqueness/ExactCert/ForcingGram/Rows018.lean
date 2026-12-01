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
# The rows `144` to `151` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `144` to `151` add to it?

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

* `forcingRowSums0145` to `forcingRowSums0152`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0145_check` to `forcingRowSums0152_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList018`, `forcingRows_check018`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `145`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0145 : ℕ :=
  computed_nat% (forcingRowSumsAt 145)

/-- The row of the node `145` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0145_check : forcingRowCheckAt 145 forcingRowSums0145 = true := by
  cega

/-- The stored value of the row of the node `146`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0146 : ℕ :=
  computed_nat% (forcingRowSumsAt 146)

/-- The row of the node `146` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0146_check : forcingRowCheckAt 146 forcingRowSums0146 = true := by
  cega

/-- The stored value of the row of the node `147`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0147 : ℕ :=
  computed_nat% (forcingRowSumsAt 147)

/-- The row of the node `147` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0147_check : forcingRowCheckAt 147 forcingRowSums0147 = true := by
  cega

/-- The stored value of the row of the node `148`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0148 : ℕ :=
  computed_nat% (forcingRowSumsAt 148)

/-- The row of the node `148` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0148_check : forcingRowCheckAt 148 forcingRowSums0148 = true := by
  cega

/-- The stored value of the row of the node `149`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0149 : ℕ :=
  computed_nat% (forcingRowSumsAt 149)

/-- The row of the node `149` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0149_check : forcingRowCheckAt 149 forcingRowSums0149 = true := by
  cega

/-- The stored value of the row of the node `150`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0150 : ℕ :=
  computed_nat% (forcingRowSumsAt 150)

/-- The row of the node `150` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0150_check : forcingRowCheckAt 150 forcingRowSums0150 = true := by
  cega

/-- The stored value of the row of the node `151`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0151 : ℕ :=
  computed_nat% (forcingRowSumsAt 151)

/-- The row of the node `151` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0151_check : forcingRowCheckAt 151 forcingRowSums0151 = true := by
  cega

/-- The stored value of the row of the node `152`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0152 : ℕ :=
  computed_nat% (forcingRowSumsAt 152)

/-- The row of the node `152` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0152_check : forcingRowCheckAt 152 forcingRowSums0152 = true := by
  cega

/-- The stored values of the rows `144` to `151`. -/
def forcingRowSumsList018 : List ℕ := [
  forcingRowSums0145, forcingRowSums0146, forcingRowSums0147, forcingRowSums0148,
  forcingRowSums0149, forcingRowSums0150, forcingRowSums0151, forcingRowSums0152]

/-- The rows `144` to `151` pass the kernel check with their stored values. -/
theorem forcingRows_check018 : ∀ r < 8,
    forcingRowCheckAt (144 + r + 1) (forcingRowSumsList018.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0145_check
  · exact forcingRowSums0146_check
  · exact forcingRowSums0147_check
  · exact forcingRowSums0148_check
  · exact forcingRowSums0149_check
  · exact forcingRowSums0150_check
  · exact forcingRowSums0151_check
  · exact forcingRowSums0152_check

end NavierStokes.Nonuniqueness.Exact.November
