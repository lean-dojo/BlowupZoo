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
# The rows `416` to `423` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `416` to `423` add to it?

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

* `forcingRowSums0417` to `forcingRowSums0424`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0417_check` to `forcingRowSums0424_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList052`, `forcingRows_check052`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `417`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0417 : ℕ :=
  computed_nat% (forcingRowSumsAt 417)

/-- The row of the node `417` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0417_check : forcingRowCheckAt 417 forcingRowSums0417 = true := by
  cega

/-- The stored value of the row of the node `418`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0418 : ℕ :=
  computed_nat% (forcingRowSumsAt 418)

/-- The row of the node `418` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0418_check : forcingRowCheckAt 418 forcingRowSums0418 = true := by
  cega

/-- The stored value of the row of the node `419`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0419 : ℕ :=
  computed_nat% (forcingRowSumsAt 419)

/-- The row of the node `419` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0419_check : forcingRowCheckAt 419 forcingRowSums0419 = true := by
  cega

/-- The stored value of the row of the node `420`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0420 : ℕ :=
  computed_nat% (forcingRowSumsAt 420)

/-- The row of the node `420` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0420_check : forcingRowCheckAt 420 forcingRowSums0420 = true := by
  cega

/-- The stored value of the row of the node `421`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0421 : ℕ :=
  computed_nat% (forcingRowSumsAt 421)

/-- The row of the node `421` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0421_check : forcingRowCheckAt 421 forcingRowSums0421 = true := by
  cega

/-- The stored value of the row of the node `422`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0422 : ℕ :=
  computed_nat% (forcingRowSumsAt 422)

/-- The row of the node `422` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0422_check : forcingRowCheckAt 422 forcingRowSums0422 = true := by
  cega

/-- The stored value of the row of the node `423`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0423 : ℕ :=
  computed_nat% (forcingRowSumsAt 423)

/-- The row of the node `423` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0423_check : forcingRowCheckAt 423 forcingRowSums0423 = true := by
  cega

/-- The stored value of the row of the node `424`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0424 : ℕ :=
  computed_nat% (forcingRowSumsAt 424)

/-- The row of the node `424` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0424_check : forcingRowCheckAt 424 forcingRowSums0424 = true := by
  cega

/-- The stored values of the rows `416` to `423`. -/
def forcingRowSumsList052 : List ℕ := [
  forcingRowSums0417, forcingRowSums0418, forcingRowSums0419, forcingRowSums0420,
  forcingRowSums0421, forcingRowSums0422, forcingRowSums0423, forcingRowSums0424]

/-- The rows `416` to `423` pass the kernel check with their stored values. -/
theorem forcingRows_check052 : ∀ r < 8,
    forcingRowCheckAt (416 + r + 1) (forcingRowSumsList052.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0417_check
  · exact forcingRowSums0418_check
  · exact forcingRowSums0419_check
  · exact forcingRowSums0420_check
  · exact forcingRowSums0421_check
  · exact forcingRowSums0422_check
  · exact forcingRowSums0423_check
  · exact forcingRowSums0424_check

end NavierStokes.Nonuniqueness.Exact.November
