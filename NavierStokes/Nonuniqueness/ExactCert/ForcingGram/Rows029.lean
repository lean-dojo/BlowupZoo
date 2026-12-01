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
# The rows `232` to `239` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `232` to `239` add to it?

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

* `forcingRowSums0233` to `forcingRowSums0240`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0233_check` to `forcingRowSums0240_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList029`, `forcingRows_check029`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `233`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0233 : ℕ :=
  computed_nat% (forcingRowSumsAt 233)

/-- The row of the node `233` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0233_check : forcingRowCheckAt 233 forcingRowSums0233 = true := by
  cega

/-- The stored value of the row of the node `234`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0234 : ℕ :=
  computed_nat% (forcingRowSumsAt 234)

/-- The row of the node `234` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0234_check : forcingRowCheckAt 234 forcingRowSums0234 = true := by
  cega

/-- The stored value of the row of the node `235`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0235 : ℕ :=
  computed_nat% (forcingRowSumsAt 235)

/-- The row of the node `235` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0235_check : forcingRowCheckAt 235 forcingRowSums0235 = true := by
  cega

/-- The stored value of the row of the node `236`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0236 : ℕ :=
  computed_nat% (forcingRowSumsAt 236)

/-- The row of the node `236` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0236_check : forcingRowCheckAt 236 forcingRowSums0236 = true := by
  cega

/-- The stored value of the row of the node `237`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0237 : ℕ :=
  computed_nat% (forcingRowSumsAt 237)

/-- The row of the node `237` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0237_check : forcingRowCheckAt 237 forcingRowSums0237 = true := by
  cega

/-- The stored value of the row of the node `238`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0238 : ℕ :=
  computed_nat% (forcingRowSumsAt 238)

/-- The row of the node `238` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0238_check : forcingRowCheckAt 238 forcingRowSums0238 = true := by
  cega

/-- The stored value of the row of the node `239`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0239 : ℕ :=
  computed_nat% (forcingRowSumsAt 239)

/-- The row of the node `239` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0239_check : forcingRowCheckAt 239 forcingRowSums0239 = true := by
  cega

/-- The stored value of the row of the node `240`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0240 : ℕ :=
  computed_nat% (forcingRowSumsAt 240)

/-- The row of the node `240` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0240_check : forcingRowCheckAt 240 forcingRowSums0240 = true := by
  cega

/-- The stored values of the rows `232` to `239`. -/
def forcingRowSumsList029 : List ℕ := [
  forcingRowSums0233, forcingRowSums0234, forcingRowSums0235, forcingRowSums0236,
  forcingRowSums0237, forcingRowSums0238, forcingRowSums0239, forcingRowSums0240]

/-- The rows `232` to `239` pass the kernel check with their stored values. -/
theorem forcingRows_check029 : ∀ r < 8,
    forcingRowCheckAt (232 + r + 1) (forcingRowSumsList029.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0233_check
  · exact forcingRowSums0234_check
  · exact forcingRowSums0235_check
  · exact forcingRowSums0236_check
  · exact forcingRowSums0237_check
  · exact forcingRowSums0238_check
  · exact forcingRowSums0239_check
  · exact forcingRowSums0240_check

end NavierStokes.Nonuniqueness.Exact.November
