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
# The rows `240` to `247` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `240` to `247` add to it?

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

* `forcingRowSums0241` to `forcingRowSums0248`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0241_check` to `forcingRowSums0248_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList030`, `forcingRows_check030`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `241`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0241 : ℕ :=
  computed_nat% (forcingRowSumsAt 241)

/-- The row of the node `241` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0241_check : forcingRowCheckAt 241 forcingRowSums0241 = true := by
  cega

/-- The stored value of the row of the node `242`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0242 : ℕ :=
  computed_nat% (forcingRowSumsAt 242)

/-- The row of the node `242` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0242_check : forcingRowCheckAt 242 forcingRowSums0242 = true := by
  cega

/-- The stored value of the row of the node `243`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0243 : ℕ :=
  computed_nat% (forcingRowSumsAt 243)

/-- The row of the node `243` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0243_check : forcingRowCheckAt 243 forcingRowSums0243 = true := by
  cega

/-- The stored value of the row of the node `244`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0244 : ℕ :=
  computed_nat% (forcingRowSumsAt 244)

/-- The row of the node `244` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0244_check : forcingRowCheckAt 244 forcingRowSums0244 = true := by
  cega

/-- The stored value of the row of the node `245`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0245 : ℕ :=
  computed_nat% (forcingRowSumsAt 245)

/-- The row of the node `245` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0245_check : forcingRowCheckAt 245 forcingRowSums0245 = true := by
  cega

/-- The stored value of the row of the node `246`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0246 : ℕ :=
  computed_nat% (forcingRowSumsAt 246)

/-- The row of the node `246` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0246_check : forcingRowCheckAt 246 forcingRowSums0246 = true := by
  cega

/-- The stored value of the row of the node `247`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0247 : ℕ :=
  computed_nat% (forcingRowSumsAt 247)

/-- The row of the node `247` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0247_check : forcingRowCheckAt 247 forcingRowSums0247 = true := by
  cega

/-- The stored value of the row of the node `248`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0248 : ℕ :=
  computed_nat% (forcingRowSumsAt 248)

/-- The row of the node `248` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0248_check : forcingRowCheckAt 248 forcingRowSums0248 = true := by
  cega

/-- The stored values of the rows `240` to `247`. -/
def forcingRowSumsList030 : List ℕ := [
  forcingRowSums0241, forcingRowSums0242, forcingRowSums0243, forcingRowSums0244,
  forcingRowSums0245, forcingRowSums0246, forcingRowSums0247, forcingRowSums0248]

/-- The rows `240` to `247` pass the kernel check with their stored values. -/
theorem forcingRows_check030 : ∀ r < 8,
    forcingRowCheckAt (240 + r + 1) (forcingRowSumsList030.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0241_check
  · exact forcingRowSums0242_check
  · exact forcingRowSums0243_check
  · exact forcingRowSums0244_check
  · exact forcingRowSums0245_check
  · exact forcingRowSums0246_check
  · exact forcingRowSums0247_check
  · exact forcingRowSums0248_check

end NavierStokes.Nonuniqueness.Exact.November
