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
# The rows `440` to `447` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `440` to `447` add to it?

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

* `forcingRowSums0441` to `forcingRowSums0448`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0441_check` to `forcingRowSums0448_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList055`, `forcingRows_check055`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `441`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0441 : ℕ :=
  computed_nat% (forcingRowSumsAt 441)

/-- The row of the node `441` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0441_check : forcingRowCheckAt 441 forcingRowSums0441 = true := by
  cega

/-- The stored value of the row of the node `442`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0442 : ℕ :=
  computed_nat% (forcingRowSumsAt 442)

/-- The row of the node `442` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0442_check : forcingRowCheckAt 442 forcingRowSums0442 = true := by
  cega

/-- The stored value of the row of the node `443`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0443 : ℕ :=
  computed_nat% (forcingRowSumsAt 443)

/-- The row of the node `443` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0443_check : forcingRowCheckAt 443 forcingRowSums0443 = true := by
  cega

/-- The stored value of the row of the node `444`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0444 : ℕ :=
  computed_nat% (forcingRowSumsAt 444)

/-- The row of the node `444` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0444_check : forcingRowCheckAt 444 forcingRowSums0444 = true := by
  cega

/-- The stored value of the row of the node `445`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0445 : ℕ :=
  computed_nat% (forcingRowSumsAt 445)

/-- The row of the node `445` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0445_check : forcingRowCheckAt 445 forcingRowSums0445 = true := by
  cega

/-- The stored value of the row of the node `446`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0446 : ℕ :=
  computed_nat% (forcingRowSumsAt 446)

/-- The row of the node `446` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0446_check : forcingRowCheckAt 446 forcingRowSums0446 = true := by
  cega

/-- The stored value of the row of the node `447`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0447 : ℕ :=
  computed_nat% (forcingRowSumsAt 447)

/-- The row of the node `447` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0447_check : forcingRowCheckAt 447 forcingRowSums0447 = true := by
  cega

/-- The stored value of the row of the node `448`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0448 : ℕ :=
  computed_nat% (forcingRowSumsAt 448)

/-- The row of the node `448` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0448_check : forcingRowCheckAt 448 forcingRowSums0448 = true := by
  cega

/-- The stored values of the rows `440` to `447`. -/
def forcingRowSumsList055 : List ℕ := [
  forcingRowSums0441, forcingRowSums0442, forcingRowSums0443, forcingRowSums0444,
  forcingRowSums0445, forcingRowSums0446, forcingRowSums0447, forcingRowSums0448]

/-- The rows `440` to `447` pass the kernel check with their stored values. -/
theorem forcingRows_check055 : ∀ r < 8,
    forcingRowCheckAt (440 + r + 1) (forcingRowSumsList055.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0441_check
  · exact forcingRowSums0442_check
  · exact forcingRowSums0443_check
  · exact forcingRowSums0444_check
  · exact forcingRowSums0445_check
  · exact forcingRowSums0446_check
  · exact forcingRowSums0447_check
  · exact forcingRowSums0448_check

end NavierStokes.Nonuniqueness.Exact.November
