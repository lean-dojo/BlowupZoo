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
# The rows `712` to `719` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `712` to `719` add to it?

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

* `forcingRowSums0713` to `forcingRowSums0720`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0713_check` to `forcingRowSums0720_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList089`, `forcingRows_check089`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `713`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0713 : ℕ :=
  computed_nat% (forcingRowSumsAt 713)

/-- The row of the node `713` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0713_check : forcingRowCheckAt 713 forcingRowSums0713 = true := by
  cega

/-- The stored value of the row of the node `714`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0714 : ℕ :=
  computed_nat% (forcingRowSumsAt 714)

/-- The row of the node `714` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0714_check : forcingRowCheckAt 714 forcingRowSums0714 = true := by
  cega

/-- The stored value of the row of the node `715`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0715 : ℕ :=
  computed_nat% (forcingRowSumsAt 715)

/-- The row of the node `715` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0715_check : forcingRowCheckAt 715 forcingRowSums0715 = true := by
  cega

/-- The stored value of the row of the node `716`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0716 : ℕ :=
  computed_nat% (forcingRowSumsAt 716)

/-- The row of the node `716` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0716_check : forcingRowCheckAt 716 forcingRowSums0716 = true := by
  cega

/-- The stored value of the row of the node `717`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0717 : ℕ :=
  computed_nat% (forcingRowSumsAt 717)

/-- The row of the node `717` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0717_check : forcingRowCheckAt 717 forcingRowSums0717 = true := by
  cega

/-- The stored value of the row of the node `718`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0718 : ℕ :=
  computed_nat% (forcingRowSumsAt 718)

/-- The row of the node `718` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0718_check : forcingRowCheckAt 718 forcingRowSums0718 = true := by
  cega

/-- The stored value of the row of the node `719`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0719 : ℕ :=
  computed_nat% (forcingRowSumsAt 719)

/-- The row of the node `719` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0719_check : forcingRowCheckAt 719 forcingRowSums0719 = true := by
  cega

/-- The stored value of the row of the node `720`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0720 : ℕ :=
  computed_nat% (forcingRowSumsAt 720)

/-- The row of the node `720` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0720_check : forcingRowCheckAt 720 forcingRowSums0720 = true := by
  cega

/-- The stored values of the rows `712` to `719`. -/
def forcingRowSumsList089 : List ℕ := [
  forcingRowSums0713, forcingRowSums0714, forcingRowSums0715, forcingRowSums0716,
  forcingRowSums0717, forcingRowSums0718, forcingRowSums0719, forcingRowSums0720]

/-- The rows `712` to `719` pass the kernel check with their stored values. -/
theorem forcingRows_check089 : ∀ r < 8,
    forcingRowCheckAt (712 + r + 1) (forcingRowSumsList089.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0713_check
  · exact forcingRowSums0714_check
  · exact forcingRowSums0715_check
  · exact forcingRowSums0716_check
  · exact forcingRowSums0717_check
  · exact forcingRowSums0718_check
  · exact forcingRowSums0719_check
  · exact forcingRowSums0720_check

end NavierStokes.Nonuniqueness.Exact.November
