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
# The rows `1200` to `1207` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1200` to `1207` add to it?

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

* `forcingRowSums1201` to `forcingRowSums1208`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1201_check` to `forcingRowSums1208_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList150`, `forcingRows_check150`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1201`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1201 : ℕ :=
  computed_nat% (forcingRowSumsAt 1201)

/-- The row of the node `1201` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1201_check : forcingRowCheckAt 1201 forcingRowSums1201 = true := by
  cega

/-- The stored value of the row of the node `1202`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1202 : ℕ :=
  computed_nat% (forcingRowSumsAt 1202)

/-- The row of the node `1202` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1202_check : forcingRowCheckAt 1202 forcingRowSums1202 = true := by
  cega

/-- The stored value of the row of the node `1203`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1203 : ℕ :=
  computed_nat% (forcingRowSumsAt 1203)

/-- The row of the node `1203` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1203_check : forcingRowCheckAt 1203 forcingRowSums1203 = true := by
  cega

/-- The stored value of the row of the node `1204`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1204 : ℕ :=
  computed_nat% (forcingRowSumsAt 1204)

/-- The row of the node `1204` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1204_check : forcingRowCheckAt 1204 forcingRowSums1204 = true := by
  cega

/-- The stored value of the row of the node `1205`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1205 : ℕ :=
  computed_nat% (forcingRowSumsAt 1205)

/-- The row of the node `1205` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1205_check : forcingRowCheckAt 1205 forcingRowSums1205 = true := by
  cega

/-- The stored value of the row of the node `1206`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1206 : ℕ :=
  computed_nat% (forcingRowSumsAt 1206)

/-- The row of the node `1206` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1206_check : forcingRowCheckAt 1206 forcingRowSums1206 = true := by
  cega

/-- The stored value of the row of the node `1207`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1207 : ℕ :=
  computed_nat% (forcingRowSumsAt 1207)

/-- The row of the node `1207` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1207_check : forcingRowCheckAt 1207 forcingRowSums1207 = true := by
  cega

/-- The stored value of the row of the node `1208`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1208 : ℕ :=
  computed_nat% (forcingRowSumsAt 1208)

/-- The row of the node `1208` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1208_check : forcingRowCheckAt 1208 forcingRowSums1208 = true := by
  cega

/-- The stored values of the rows `1200` to `1207`. -/
def forcingRowSumsList150 : List ℕ := [
  forcingRowSums1201, forcingRowSums1202, forcingRowSums1203, forcingRowSums1204,
  forcingRowSums1205, forcingRowSums1206, forcingRowSums1207, forcingRowSums1208]

/-- The rows `1200` to `1207` pass the kernel check with their stored values. -/
theorem forcingRows_check150 : ∀ r < 8,
    forcingRowCheckAt (1200 + r + 1) (forcingRowSumsList150.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1201_check
  · exact forcingRowSums1202_check
  · exact forcingRowSums1203_check
  · exact forcingRowSums1204_check
  · exact forcingRowSums1205_check
  · exact forcingRowSums1206_check
  · exact forcingRowSums1207_check
  · exact forcingRowSums1208_check

end NavierStokes.Nonuniqueness.Exact.November
