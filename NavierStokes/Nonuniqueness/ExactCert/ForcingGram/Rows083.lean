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
# The rows `664` to `671` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `664` to `671` add to it?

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

* `forcingRowSums0665` to `forcingRowSums0672`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0665_check` to `forcingRowSums0672_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList083`, `forcingRows_check083`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `665`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0665 : ℕ :=
  computed_nat% (forcingRowSumsAt 665)

/-- The row of the node `665` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0665_check : forcingRowCheckAt 665 forcingRowSums0665 = true := by
  cega

/-- The stored value of the row of the node `666`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0666 : ℕ :=
  computed_nat% (forcingRowSumsAt 666)

/-- The row of the node `666` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0666_check : forcingRowCheckAt 666 forcingRowSums0666 = true := by
  cega

/-- The stored value of the row of the node `667`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0667 : ℕ :=
  computed_nat% (forcingRowSumsAt 667)

/-- The row of the node `667` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0667_check : forcingRowCheckAt 667 forcingRowSums0667 = true := by
  cega

/-- The stored value of the row of the node `668`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0668 : ℕ :=
  computed_nat% (forcingRowSumsAt 668)

/-- The row of the node `668` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0668_check : forcingRowCheckAt 668 forcingRowSums0668 = true := by
  cega

/-- The stored value of the row of the node `669`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0669 : ℕ :=
  computed_nat% (forcingRowSumsAt 669)

/-- The row of the node `669` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0669_check : forcingRowCheckAt 669 forcingRowSums0669 = true := by
  cega

/-- The stored value of the row of the node `670`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0670 : ℕ :=
  computed_nat% (forcingRowSumsAt 670)

/-- The row of the node `670` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0670_check : forcingRowCheckAt 670 forcingRowSums0670 = true := by
  cega

/-- The stored value of the row of the node `671`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0671 : ℕ :=
  computed_nat% (forcingRowSumsAt 671)

/-- The row of the node `671` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0671_check : forcingRowCheckAt 671 forcingRowSums0671 = true := by
  cega

/-- The stored value of the row of the node `672`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0672 : ℕ :=
  computed_nat% (forcingRowSumsAt 672)

/-- The row of the node `672` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0672_check : forcingRowCheckAt 672 forcingRowSums0672 = true := by
  cega

/-- The stored values of the rows `664` to `671`. -/
def forcingRowSumsList083 : List ℕ := [
  forcingRowSums0665, forcingRowSums0666, forcingRowSums0667, forcingRowSums0668,
  forcingRowSums0669, forcingRowSums0670, forcingRowSums0671, forcingRowSums0672]

/-- The rows `664` to `671` pass the kernel check with their stored values. -/
theorem forcingRows_check083 : ∀ r < 8,
    forcingRowCheckAt (664 + r + 1) (forcingRowSumsList083.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0665_check
  · exact forcingRowSums0666_check
  · exact forcingRowSums0667_check
  · exact forcingRowSums0668_check
  · exact forcingRowSums0669_check
  · exact forcingRowSums0670_check
  · exact forcingRowSums0671_check
  · exact forcingRowSums0672_check

end NavierStokes.Nonuniqueness.Exact.November
