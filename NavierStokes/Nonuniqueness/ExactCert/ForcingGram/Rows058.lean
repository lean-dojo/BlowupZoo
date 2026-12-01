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
# The rows `464` to `471` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `464` to `471` add to it?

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

* `forcingRowSums0465` to `forcingRowSums0472`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0465_check` to `forcingRowSums0472_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList058`, `forcingRows_check058`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `465`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0465 : ℕ :=
  computed_nat% (forcingRowSumsAt 465)

/-- The row of the node `465` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0465_check : forcingRowCheckAt 465 forcingRowSums0465 = true := by
  cega

/-- The stored value of the row of the node `466`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0466 : ℕ :=
  computed_nat% (forcingRowSumsAt 466)

/-- The row of the node `466` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0466_check : forcingRowCheckAt 466 forcingRowSums0466 = true := by
  cega

/-- The stored value of the row of the node `467`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0467 : ℕ :=
  computed_nat% (forcingRowSumsAt 467)

/-- The row of the node `467` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0467_check : forcingRowCheckAt 467 forcingRowSums0467 = true := by
  cega

/-- The stored value of the row of the node `468`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0468 : ℕ :=
  computed_nat% (forcingRowSumsAt 468)

/-- The row of the node `468` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0468_check : forcingRowCheckAt 468 forcingRowSums0468 = true := by
  cega

/-- The stored value of the row of the node `469`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0469 : ℕ :=
  computed_nat% (forcingRowSumsAt 469)

/-- The row of the node `469` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0469_check : forcingRowCheckAt 469 forcingRowSums0469 = true := by
  cega

/-- The stored value of the row of the node `470`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0470 : ℕ :=
  computed_nat% (forcingRowSumsAt 470)

/-- The row of the node `470` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0470_check : forcingRowCheckAt 470 forcingRowSums0470 = true := by
  cega

/-- The stored value of the row of the node `471`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0471 : ℕ :=
  computed_nat% (forcingRowSumsAt 471)

/-- The row of the node `471` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0471_check : forcingRowCheckAt 471 forcingRowSums0471 = true := by
  cega

/-- The stored value of the row of the node `472`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0472 : ℕ :=
  computed_nat% (forcingRowSumsAt 472)

/-- The row of the node `472` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0472_check : forcingRowCheckAt 472 forcingRowSums0472 = true := by
  cega

/-- The stored values of the rows `464` to `471`. -/
def forcingRowSumsList058 : List ℕ := [
  forcingRowSums0465, forcingRowSums0466, forcingRowSums0467, forcingRowSums0468,
  forcingRowSums0469, forcingRowSums0470, forcingRowSums0471, forcingRowSums0472]

/-- The rows `464` to `471` pass the kernel check with their stored values. -/
theorem forcingRows_check058 : ∀ r < 8,
    forcingRowCheckAt (464 + r + 1) (forcingRowSumsList058.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0465_check
  · exact forcingRowSums0466_check
  · exact forcingRowSums0467_check
  · exact forcingRowSums0468_check
  · exact forcingRowSums0469_check
  · exact forcingRowSums0470_check
  · exact forcingRowSums0471_check
  · exact forcingRowSums0472_check

end NavierStokes.Nonuniqueness.Exact.November
