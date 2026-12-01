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
# The rows `272` to `279` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `272` to `279` add to it?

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

* `forcingRowSums0273` to `forcingRowSums0280`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0273_check` to `forcingRowSums0280_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList034`, `forcingRows_check034`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `273`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0273 : ℕ :=
  computed_nat% (forcingRowSumsAt 273)

/-- The row of the node `273` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0273_check : forcingRowCheckAt 273 forcingRowSums0273 = true := by
  cega

/-- The stored value of the row of the node `274`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0274 : ℕ :=
  computed_nat% (forcingRowSumsAt 274)

/-- The row of the node `274` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0274_check : forcingRowCheckAt 274 forcingRowSums0274 = true := by
  cega

/-- The stored value of the row of the node `275`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0275 : ℕ :=
  computed_nat% (forcingRowSumsAt 275)

/-- The row of the node `275` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0275_check : forcingRowCheckAt 275 forcingRowSums0275 = true := by
  cega

/-- The stored value of the row of the node `276`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0276 : ℕ :=
  computed_nat% (forcingRowSumsAt 276)

/-- The row of the node `276` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0276_check : forcingRowCheckAt 276 forcingRowSums0276 = true := by
  cega

/-- The stored value of the row of the node `277`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0277 : ℕ :=
  computed_nat% (forcingRowSumsAt 277)

/-- The row of the node `277` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0277_check : forcingRowCheckAt 277 forcingRowSums0277 = true := by
  cega

/-- The stored value of the row of the node `278`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0278 : ℕ :=
  computed_nat% (forcingRowSumsAt 278)

/-- The row of the node `278` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0278_check : forcingRowCheckAt 278 forcingRowSums0278 = true := by
  cega

/-- The stored value of the row of the node `279`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0279 : ℕ :=
  computed_nat% (forcingRowSumsAt 279)

/-- The row of the node `279` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0279_check : forcingRowCheckAt 279 forcingRowSums0279 = true := by
  cega

/-- The stored value of the row of the node `280`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0280 : ℕ :=
  computed_nat% (forcingRowSumsAt 280)

/-- The row of the node `280` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0280_check : forcingRowCheckAt 280 forcingRowSums0280 = true := by
  cega

/-- The stored values of the rows `272` to `279`. -/
def forcingRowSumsList034 : List ℕ := [
  forcingRowSums0273, forcingRowSums0274, forcingRowSums0275, forcingRowSums0276,
  forcingRowSums0277, forcingRowSums0278, forcingRowSums0279, forcingRowSums0280]

/-- The rows `272` to `279` pass the kernel check with their stored values. -/
theorem forcingRows_check034 : ∀ r < 8,
    forcingRowCheckAt (272 + r + 1) (forcingRowSumsList034.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0273_check
  · exact forcingRowSums0274_check
  · exact forcingRowSums0275_check
  · exact forcingRowSums0276_check
  · exact forcingRowSums0277_check
  · exact forcingRowSums0278_check
  · exact forcingRowSums0279_check
  · exact forcingRowSums0280_check

end NavierStokes.Nonuniqueness.Exact.November
