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
# The rows `752` to `759` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `752` to `759` add to it?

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

* `forcingRowSums0753` to `forcingRowSums0760`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0753_check` to `forcingRowSums0760_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList094`, `forcingRows_check094`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `753`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0753 : ℕ :=
  computed_nat% (forcingRowSumsAt 753)

/-- The row of the node `753` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0753_check : forcingRowCheckAt 753 forcingRowSums0753 = true := by
  cega

/-- The stored value of the row of the node `754`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0754 : ℕ :=
  computed_nat% (forcingRowSumsAt 754)

/-- The row of the node `754` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0754_check : forcingRowCheckAt 754 forcingRowSums0754 = true := by
  cega

/-- The stored value of the row of the node `755`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0755 : ℕ :=
  computed_nat% (forcingRowSumsAt 755)

/-- The row of the node `755` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0755_check : forcingRowCheckAt 755 forcingRowSums0755 = true := by
  cega

/-- The stored value of the row of the node `756`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0756 : ℕ :=
  computed_nat% (forcingRowSumsAt 756)

/-- The row of the node `756` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0756_check : forcingRowCheckAt 756 forcingRowSums0756 = true := by
  cega

/-- The stored value of the row of the node `757`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0757 : ℕ :=
  computed_nat% (forcingRowSumsAt 757)

/-- The row of the node `757` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0757_check : forcingRowCheckAt 757 forcingRowSums0757 = true := by
  cega

/-- The stored value of the row of the node `758`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0758 : ℕ :=
  computed_nat% (forcingRowSumsAt 758)

/-- The row of the node `758` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0758_check : forcingRowCheckAt 758 forcingRowSums0758 = true := by
  cega

/-- The stored value of the row of the node `759`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0759 : ℕ :=
  computed_nat% (forcingRowSumsAt 759)

/-- The row of the node `759` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0759_check : forcingRowCheckAt 759 forcingRowSums0759 = true := by
  cega

/-- The stored value of the row of the node `760`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0760 : ℕ :=
  computed_nat% (forcingRowSumsAt 760)

/-- The row of the node `760` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0760_check : forcingRowCheckAt 760 forcingRowSums0760 = true := by
  cega

/-- The stored values of the rows `752` to `759`. -/
def forcingRowSumsList094 : List ℕ := [
  forcingRowSums0753, forcingRowSums0754, forcingRowSums0755, forcingRowSums0756,
  forcingRowSums0757, forcingRowSums0758, forcingRowSums0759, forcingRowSums0760]

/-- The rows `752` to `759` pass the kernel check with their stored values. -/
theorem forcingRows_check094 : ∀ r < 8,
    forcingRowCheckAt (752 + r + 1) (forcingRowSumsList094.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0753_check
  · exact forcingRowSums0754_check
  · exact forcingRowSums0755_check
  · exact forcingRowSums0756_check
  · exact forcingRowSums0757_check
  · exact forcingRowSums0758_check
  · exact forcingRowSums0759_check
  · exact forcingRowSums0760_check

end NavierStokes.Nonuniqueness.Exact.November
