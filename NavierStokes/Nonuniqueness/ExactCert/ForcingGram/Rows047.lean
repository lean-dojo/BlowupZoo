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
# The rows `376` to `383` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `376` to `383` add to it?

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

* `forcingRowSums0377` to `forcingRowSums0384`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0377_check` to `forcingRowSums0384_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList047`, `forcingRows_check047`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `377`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0377 : ℕ :=
  computed_nat% (forcingRowSumsAt 377)

/-- The row of the node `377` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0377_check : forcingRowCheckAt 377 forcingRowSums0377 = true := by
  cega

/-- The stored value of the row of the node `378`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0378 : ℕ :=
  computed_nat% (forcingRowSumsAt 378)

/-- The row of the node `378` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0378_check : forcingRowCheckAt 378 forcingRowSums0378 = true := by
  cega

/-- The stored value of the row of the node `379`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0379 : ℕ :=
  computed_nat% (forcingRowSumsAt 379)

/-- The row of the node `379` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0379_check : forcingRowCheckAt 379 forcingRowSums0379 = true := by
  cega

/-- The stored value of the row of the node `380`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0380 : ℕ :=
  computed_nat% (forcingRowSumsAt 380)

/-- The row of the node `380` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0380_check : forcingRowCheckAt 380 forcingRowSums0380 = true := by
  cega

/-- The stored value of the row of the node `381`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0381 : ℕ :=
  computed_nat% (forcingRowSumsAt 381)

/-- The row of the node `381` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0381_check : forcingRowCheckAt 381 forcingRowSums0381 = true := by
  cega

/-- The stored value of the row of the node `382`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0382 : ℕ :=
  computed_nat% (forcingRowSumsAt 382)

/-- The row of the node `382` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0382_check : forcingRowCheckAt 382 forcingRowSums0382 = true := by
  cega

/-- The stored value of the row of the node `383`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0383 : ℕ :=
  computed_nat% (forcingRowSumsAt 383)

/-- The row of the node `383` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0383_check : forcingRowCheckAt 383 forcingRowSums0383 = true := by
  cega

/-- The stored value of the row of the node `384`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0384 : ℕ :=
  computed_nat% (forcingRowSumsAt 384)

/-- The row of the node `384` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0384_check : forcingRowCheckAt 384 forcingRowSums0384 = true := by
  cega

/-- The stored values of the rows `376` to `383`. -/
def forcingRowSumsList047 : List ℕ := [
  forcingRowSums0377, forcingRowSums0378, forcingRowSums0379, forcingRowSums0380,
  forcingRowSums0381, forcingRowSums0382, forcingRowSums0383, forcingRowSums0384]

/-- The rows `376` to `383` pass the kernel check with their stored values. -/
theorem forcingRows_check047 : ∀ r < 8,
    forcingRowCheckAt (376 + r + 1) (forcingRowSumsList047.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0377_check
  · exact forcingRowSums0378_check
  · exact forcingRowSums0379_check
  · exact forcingRowSums0380_check
  · exact forcingRowSums0381_check
  · exact forcingRowSums0382_check
  · exact forcingRowSums0383_check
  · exact forcingRowSums0384_check

end NavierStokes.Nonuniqueness.Exact.November
