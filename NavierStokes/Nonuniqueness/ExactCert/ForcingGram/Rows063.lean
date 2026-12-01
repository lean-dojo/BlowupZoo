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
# The rows `504` to `511` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `504` to `511` add to it?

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

* `forcingRowSums0505` to `forcingRowSums0512`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0505_check` to `forcingRowSums0512_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList063`, `forcingRows_check063`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `505`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0505 : ℕ :=
  computed_nat% (forcingRowSumsAt 505)

/-- The row of the node `505` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0505_check : forcingRowCheckAt 505 forcingRowSums0505 = true := by
  cega

/-- The stored value of the row of the node `506`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0506 : ℕ :=
  computed_nat% (forcingRowSumsAt 506)

/-- The row of the node `506` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0506_check : forcingRowCheckAt 506 forcingRowSums0506 = true := by
  cega

/-- The stored value of the row of the node `507`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0507 : ℕ :=
  computed_nat% (forcingRowSumsAt 507)

/-- The row of the node `507` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0507_check : forcingRowCheckAt 507 forcingRowSums0507 = true := by
  cega

/-- The stored value of the row of the node `508`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0508 : ℕ :=
  computed_nat% (forcingRowSumsAt 508)

/-- The row of the node `508` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0508_check : forcingRowCheckAt 508 forcingRowSums0508 = true := by
  cega

/-- The stored value of the row of the node `509`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0509 : ℕ :=
  computed_nat% (forcingRowSumsAt 509)

/-- The row of the node `509` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0509_check : forcingRowCheckAt 509 forcingRowSums0509 = true := by
  cega

/-- The stored value of the row of the node `510`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0510 : ℕ :=
  computed_nat% (forcingRowSumsAt 510)

/-- The row of the node `510` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0510_check : forcingRowCheckAt 510 forcingRowSums0510 = true := by
  cega

/-- The stored value of the row of the node `511`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0511 : ℕ :=
  computed_nat% (forcingRowSumsAt 511)

/-- The row of the node `511` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0511_check : forcingRowCheckAt 511 forcingRowSums0511 = true := by
  cega

/-- The stored value of the row of the node `512`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0512 : ℕ :=
  computed_nat% (forcingRowSumsAt 512)

/-- The row of the node `512` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0512_check : forcingRowCheckAt 512 forcingRowSums0512 = true := by
  cega

/-- The stored values of the rows `504` to `511`. -/
def forcingRowSumsList063 : List ℕ := [
  forcingRowSums0505, forcingRowSums0506, forcingRowSums0507, forcingRowSums0508,
  forcingRowSums0509, forcingRowSums0510, forcingRowSums0511, forcingRowSums0512]

/-- The rows `504` to `511` pass the kernel check with their stored values. -/
theorem forcingRows_check063 : ∀ r < 8,
    forcingRowCheckAt (504 + r + 1) (forcingRowSumsList063.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0505_check
  · exact forcingRowSums0506_check
  · exact forcingRowSums0507_check
  · exact forcingRowSums0508_check
  · exact forcingRowSums0509_check
  · exact forcingRowSums0510_check
  · exact forcingRowSums0511_check
  · exact forcingRowSums0512_check

end NavierStokes.Nonuniqueness.Exact.November
