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
# The rows `216` to `223` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `216` to `223` add to it?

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

* `forcingRowSums0217` to `forcingRowSums0224`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0217_check` to `forcingRowSums0224_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList027`, `forcingRows_check027`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `217`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0217 : ℕ :=
  computed_nat% (forcingRowSumsAt 217)

/-- The row of the node `217` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0217_check : forcingRowCheckAt 217 forcingRowSums0217 = true := by
  cega

/-- The stored value of the row of the node `218`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0218 : ℕ :=
  computed_nat% (forcingRowSumsAt 218)

/-- The row of the node `218` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0218_check : forcingRowCheckAt 218 forcingRowSums0218 = true := by
  cega

/-- The stored value of the row of the node `219`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0219 : ℕ :=
  computed_nat% (forcingRowSumsAt 219)

/-- The row of the node `219` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0219_check : forcingRowCheckAt 219 forcingRowSums0219 = true := by
  cega

/-- The stored value of the row of the node `220`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0220 : ℕ :=
  computed_nat% (forcingRowSumsAt 220)

/-- The row of the node `220` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0220_check : forcingRowCheckAt 220 forcingRowSums0220 = true := by
  cega

/-- The stored value of the row of the node `221`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0221 : ℕ :=
  computed_nat% (forcingRowSumsAt 221)

/-- The row of the node `221` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0221_check : forcingRowCheckAt 221 forcingRowSums0221 = true := by
  cega

/-- The stored value of the row of the node `222`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0222 : ℕ :=
  computed_nat% (forcingRowSumsAt 222)

/-- The row of the node `222` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0222_check : forcingRowCheckAt 222 forcingRowSums0222 = true := by
  cega

/-- The stored value of the row of the node `223`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0223 : ℕ :=
  computed_nat% (forcingRowSumsAt 223)

/-- The row of the node `223` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0223_check : forcingRowCheckAt 223 forcingRowSums0223 = true := by
  cega

/-- The stored value of the row of the node `224`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0224 : ℕ :=
  computed_nat% (forcingRowSumsAt 224)

/-- The row of the node `224` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0224_check : forcingRowCheckAt 224 forcingRowSums0224 = true := by
  cega

/-- The stored values of the rows `216` to `223`. -/
def forcingRowSumsList027 : List ℕ := [
  forcingRowSums0217, forcingRowSums0218, forcingRowSums0219, forcingRowSums0220,
  forcingRowSums0221, forcingRowSums0222, forcingRowSums0223, forcingRowSums0224]

/-- The rows `216` to `223` pass the kernel check with their stored values. -/
theorem forcingRows_check027 : ∀ r < 8,
    forcingRowCheckAt (216 + r + 1) (forcingRowSumsList027.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0217_check
  · exact forcingRowSums0218_check
  · exact forcingRowSums0219_check
  · exact forcingRowSums0220_check
  · exact forcingRowSums0221_check
  · exact forcingRowSums0222_check
  · exact forcingRowSums0223_check
  · exact forcingRowSums0224_check

end NavierStokes.Nonuniqueness.Exact.November
