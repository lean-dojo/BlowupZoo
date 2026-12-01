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
# The rows `768` to `775` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `768` to `775` add to it?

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

* `forcingRowSums0769` to `forcingRowSums0776`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0769_check` to `forcingRowSums0776_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList096`, `forcingRows_check096`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `769`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0769 : ℕ :=
  computed_nat% (forcingRowSumsAt 769)

/-- The row of the node `769` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0769_check : forcingRowCheckAt 769 forcingRowSums0769 = true := by
  cega

/-- The stored value of the row of the node `770`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0770 : ℕ :=
  computed_nat% (forcingRowSumsAt 770)

/-- The row of the node `770` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0770_check : forcingRowCheckAt 770 forcingRowSums0770 = true := by
  cega

/-- The stored value of the row of the node `771`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0771 : ℕ :=
  computed_nat% (forcingRowSumsAt 771)

/-- The row of the node `771` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0771_check : forcingRowCheckAt 771 forcingRowSums0771 = true := by
  cega

/-- The stored value of the row of the node `772`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0772 : ℕ :=
  computed_nat% (forcingRowSumsAt 772)

/-- The row of the node `772` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0772_check : forcingRowCheckAt 772 forcingRowSums0772 = true := by
  cega

/-- The stored value of the row of the node `773`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0773 : ℕ :=
  computed_nat% (forcingRowSumsAt 773)

/-- The row of the node `773` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0773_check : forcingRowCheckAt 773 forcingRowSums0773 = true := by
  cega

/-- The stored value of the row of the node `774`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0774 : ℕ :=
  computed_nat% (forcingRowSumsAt 774)

/-- The row of the node `774` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0774_check : forcingRowCheckAt 774 forcingRowSums0774 = true := by
  cega

/-- The stored value of the row of the node `775`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0775 : ℕ :=
  computed_nat% (forcingRowSumsAt 775)

/-- The row of the node `775` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0775_check : forcingRowCheckAt 775 forcingRowSums0775 = true := by
  cega

/-- The stored value of the row of the node `776`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0776 : ℕ :=
  computed_nat% (forcingRowSumsAt 776)

/-- The row of the node `776` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0776_check : forcingRowCheckAt 776 forcingRowSums0776 = true := by
  cega

/-- The stored values of the rows `768` to `775`. -/
def forcingRowSumsList096 : List ℕ := [
  forcingRowSums0769, forcingRowSums0770, forcingRowSums0771, forcingRowSums0772,
  forcingRowSums0773, forcingRowSums0774, forcingRowSums0775, forcingRowSums0776]

/-- The rows `768` to `775` pass the kernel check with their stored values. -/
theorem forcingRows_check096 : ∀ r < 8,
    forcingRowCheckAt (768 + r + 1) (forcingRowSumsList096.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0769_check
  · exact forcingRowSums0770_check
  · exact forcingRowSums0771_check
  · exact forcingRowSums0772_check
  · exact forcingRowSums0773_check
  · exact forcingRowSums0774_check
  · exact forcingRowSums0775_check
  · exact forcingRowSums0776_check

end NavierStokes.Nonuniqueness.Exact.November
