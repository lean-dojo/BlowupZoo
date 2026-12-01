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
# The rows `248` to `255` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `248` to `255` add to it?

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

* `forcingRowSums0249` to `forcingRowSums0256`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0249_check` to `forcingRowSums0256_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList031`, `forcingRows_check031`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `249`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0249 : ℕ :=
  computed_nat% (forcingRowSumsAt 249)

/-- The row of the node `249` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0249_check : forcingRowCheckAt 249 forcingRowSums0249 = true := by
  cega

/-- The stored value of the row of the node `250`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0250 : ℕ :=
  computed_nat% (forcingRowSumsAt 250)

/-- The row of the node `250` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0250_check : forcingRowCheckAt 250 forcingRowSums0250 = true := by
  cega

/-- The stored value of the row of the node `251`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0251 : ℕ :=
  computed_nat% (forcingRowSumsAt 251)

/-- The row of the node `251` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0251_check : forcingRowCheckAt 251 forcingRowSums0251 = true := by
  cega

/-- The stored value of the row of the node `252`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0252 : ℕ :=
  computed_nat% (forcingRowSumsAt 252)

/-- The row of the node `252` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0252_check : forcingRowCheckAt 252 forcingRowSums0252 = true := by
  cega

/-- The stored value of the row of the node `253`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0253 : ℕ :=
  computed_nat% (forcingRowSumsAt 253)

/-- The row of the node `253` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0253_check : forcingRowCheckAt 253 forcingRowSums0253 = true := by
  cega

/-- The stored value of the row of the node `254`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0254 : ℕ :=
  computed_nat% (forcingRowSumsAt 254)

/-- The row of the node `254` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0254_check : forcingRowCheckAt 254 forcingRowSums0254 = true := by
  cega

/-- The stored value of the row of the node `255`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0255 : ℕ :=
  computed_nat% (forcingRowSumsAt 255)

/-- The row of the node `255` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0255_check : forcingRowCheckAt 255 forcingRowSums0255 = true := by
  cega

/-- The stored value of the row of the node `256`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0256 : ℕ :=
  computed_nat% (forcingRowSumsAt 256)

/-- The row of the node `256` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0256_check : forcingRowCheckAt 256 forcingRowSums0256 = true := by
  cega

/-- The stored values of the rows `248` to `255`. -/
def forcingRowSumsList031 : List ℕ := [
  forcingRowSums0249, forcingRowSums0250, forcingRowSums0251, forcingRowSums0252,
  forcingRowSums0253, forcingRowSums0254, forcingRowSums0255, forcingRowSums0256]

/-- The rows `248` to `255` pass the kernel check with their stored values. -/
theorem forcingRows_check031 : ∀ r < 8,
    forcingRowCheckAt (248 + r + 1) (forcingRowSumsList031.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0249_check
  · exact forcingRowSums0250_check
  · exact forcingRowSums0251_check
  · exact forcingRowSums0252_check
  · exact forcingRowSums0253_check
  · exact forcingRowSums0254_check
  · exact forcingRowSums0255_check
  · exact forcingRowSums0256_check

end NavierStokes.Nonuniqueness.Exact.November
