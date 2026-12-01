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
# The rows `168` to `175` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `168` to `175` add to it?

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

* `forcingRowSums0169` to `forcingRowSums0176`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0169_check` to `forcingRowSums0176_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList021`, `forcingRows_check021`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `169`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0169 : ℕ :=
  computed_nat% (forcingRowSumsAt 169)

/-- The row of the node `169` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0169_check : forcingRowCheckAt 169 forcingRowSums0169 = true := by
  cega

/-- The stored value of the row of the node `170`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0170 : ℕ :=
  computed_nat% (forcingRowSumsAt 170)

/-- The row of the node `170` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0170_check : forcingRowCheckAt 170 forcingRowSums0170 = true := by
  cega

/-- The stored value of the row of the node `171`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0171 : ℕ :=
  computed_nat% (forcingRowSumsAt 171)

/-- The row of the node `171` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0171_check : forcingRowCheckAt 171 forcingRowSums0171 = true := by
  cega

/-- The stored value of the row of the node `172`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0172 : ℕ :=
  computed_nat% (forcingRowSumsAt 172)

/-- The row of the node `172` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0172_check : forcingRowCheckAt 172 forcingRowSums0172 = true := by
  cega

/-- The stored value of the row of the node `173`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0173 : ℕ :=
  computed_nat% (forcingRowSumsAt 173)

/-- The row of the node `173` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0173_check : forcingRowCheckAt 173 forcingRowSums0173 = true := by
  cega

/-- The stored value of the row of the node `174`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0174 : ℕ :=
  computed_nat% (forcingRowSumsAt 174)

/-- The row of the node `174` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0174_check : forcingRowCheckAt 174 forcingRowSums0174 = true := by
  cega

/-- The stored value of the row of the node `175`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0175 : ℕ :=
  computed_nat% (forcingRowSumsAt 175)

/-- The row of the node `175` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0175_check : forcingRowCheckAt 175 forcingRowSums0175 = true := by
  cega

/-- The stored value of the row of the node `176`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0176 : ℕ :=
  computed_nat% (forcingRowSumsAt 176)

/-- The row of the node `176` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0176_check : forcingRowCheckAt 176 forcingRowSums0176 = true := by
  cega

/-- The stored values of the rows `168` to `175`. -/
def forcingRowSumsList021 : List ℕ := [
  forcingRowSums0169, forcingRowSums0170, forcingRowSums0171, forcingRowSums0172,
  forcingRowSums0173, forcingRowSums0174, forcingRowSums0175, forcingRowSums0176]

/-- The rows `168` to `175` pass the kernel check with their stored values. -/
theorem forcingRows_check021 : ∀ r < 8,
    forcingRowCheckAt (168 + r + 1) (forcingRowSumsList021.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0169_check
  · exact forcingRowSums0170_check
  · exact forcingRowSums0171_check
  · exact forcingRowSums0172_check
  · exact forcingRowSums0173_check
  · exact forcingRowSums0174_check
  · exact forcingRowSums0175_check
  · exact forcingRowSums0176_check

end NavierStokes.Nonuniqueness.Exact.November
