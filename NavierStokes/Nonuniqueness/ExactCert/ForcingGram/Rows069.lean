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
# The rows `552` to `559` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `552` to `559` add to it?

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

* `forcingRowSums0553` to `forcingRowSums0560`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0553_check` to `forcingRowSums0560_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList069`, `forcingRows_check069`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `553`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0553 : ℕ :=
  computed_nat% (forcingRowSumsAt 553)

/-- The row of the node `553` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0553_check : forcingRowCheckAt 553 forcingRowSums0553 = true := by
  cega

/-- The stored value of the row of the node `554`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0554 : ℕ :=
  computed_nat% (forcingRowSumsAt 554)

/-- The row of the node `554` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0554_check : forcingRowCheckAt 554 forcingRowSums0554 = true := by
  cega

/-- The stored value of the row of the node `555`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0555 : ℕ :=
  computed_nat% (forcingRowSumsAt 555)

/-- The row of the node `555` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0555_check : forcingRowCheckAt 555 forcingRowSums0555 = true := by
  cega

/-- The stored value of the row of the node `556`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0556 : ℕ :=
  computed_nat% (forcingRowSumsAt 556)

/-- The row of the node `556` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0556_check : forcingRowCheckAt 556 forcingRowSums0556 = true := by
  cega

/-- The stored value of the row of the node `557`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0557 : ℕ :=
  computed_nat% (forcingRowSumsAt 557)

/-- The row of the node `557` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0557_check : forcingRowCheckAt 557 forcingRowSums0557 = true := by
  cega

/-- The stored value of the row of the node `558`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0558 : ℕ :=
  computed_nat% (forcingRowSumsAt 558)

/-- The row of the node `558` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0558_check : forcingRowCheckAt 558 forcingRowSums0558 = true := by
  cega

/-- The stored value of the row of the node `559`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0559 : ℕ :=
  computed_nat% (forcingRowSumsAt 559)

/-- The row of the node `559` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0559_check : forcingRowCheckAt 559 forcingRowSums0559 = true := by
  cega

/-- The stored value of the row of the node `560`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0560 : ℕ :=
  computed_nat% (forcingRowSumsAt 560)

/-- The row of the node `560` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0560_check : forcingRowCheckAt 560 forcingRowSums0560 = true := by
  cega

/-- The stored values of the rows `552` to `559`. -/
def forcingRowSumsList069 : List ℕ := [
  forcingRowSums0553, forcingRowSums0554, forcingRowSums0555, forcingRowSums0556,
  forcingRowSums0557, forcingRowSums0558, forcingRowSums0559, forcingRowSums0560]

/-- The rows `552` to `559` pass the kernel check with their stored values. -/
theorem forcingRows_check069 : ∀ r < 8,
    forcingRowCheckAt (552 + r + 1) (forcingRowSumsList069.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0553_check
  · exact forcingRowSums0554_check
  · exact forcingRowSums0555_check
  · exact forcingRowSums0556_check
  · exact forcingRowSums0557_check
  · exact forcingRowSums0558_check
  · exact forcingRowSums0559_check
  · exact forcingRowSums0560_check

end NavierStokes.Nonuniqueness.Exact.November
