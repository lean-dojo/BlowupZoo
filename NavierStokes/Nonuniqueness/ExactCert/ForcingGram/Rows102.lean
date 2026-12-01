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
# The rows `816` to `823` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `816` to `823` add to it?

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

* `forcingRowSums0817` to `forcingRowSums0824`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0817_check` to `forcingRowSums0824_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList102`, `forcingRows_check102`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `817`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0817 : ℕ :=
  computed_nat% (forcingRowSumsAt 817)

/-- The row of the node `817` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0817_check : forcingRowCheckAt 817 forcingRowSums0817 = true := by
  cega

/-- The stored value of the row of the node `818`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0818 : ℕ :=
  computed_nat% (forcingRowSumsAt 818)

/-- The row of the node `818` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0818_check : forcingRowCheckAt 818 forcingRowSums0818 = true := by
  cega

/-- The stored value of the row of the node `819`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0819 : ℕ :=
  computed_nat% (forcingRowSumsAt 819)

/-- The row of the node `819` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0819_check : forcingRowCheckAt 819 forcingRowSums0819 = true := by
  cega

/-- The stored value of the row of the node `820`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0820 : ℕ :=
  computed_nat% (forcingRowSumsAt 820)

/-- The row of the node `820` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0820_check : forcingRowCheckAt 820 forcingRowSums0820 = true := by
  cega

/-- The stored value of the row of the node `821`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0821 : ℕ :=
  computed_nat% (forcingRowSumsAt 821)

/-- The row of the node `821` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0821_check : forcingRowCheckAt 821 forcingRowSums0821 = true := by
  cega

/-- The stored value of the row of the node `822`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0822 : ℕ :=
  computed_nat% (forcingRowSumsAt 822)

/-- The row of the node `822` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0822_check : forcingRowCheckAt 822 forcingRowSums0822 = true := by
  cega

/-- The stored value of the row of the node `823`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0823 : ℕ :=
  computed_nat% (forcingRowSumsAt 823)

/-- The row of the node `823` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0823_check : forcingRowCheckAt 823 forcingRowSums0823 = true := by
  cega

/-- The stored value of the row of the node `824`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0824 : ℕ :=
  computed_nat% (forcingRowSumsAt 824)

/-- The row of the node `824` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0824_check : forcingRowCheckAt 824 forcingRowSums0824 = true := by
  cega

/-- The stored values of the rows `816` to `823`. -/
def forcingRowSumsList102 : List ℕ := [
  forcingRowSums0817, forcingRowSums0818, forcingRowSums0819, forcingRowSums0820,
  forcingRowSums0821, forcingRowSums0822, forcingRowSums0823, forcingRowSums0824]

/-- The rows `816` to `823` pass the kernel check with their stored values. -/
theorem forcingRows_check102 : ∀ r < 8,
    forcingRowCheckAt (816 + r + 1) (forcingRowSumsList102.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0817_check
  · exact forcingRowSums0818_check
  · exact forcingRowSums0819_check
  · exact forcingRowSums0820_check
  · exact forcingRowSums0821_check
  · exact forcingRowSums0822_check
  · exact forcingRowSums0823_check
  · exact forcingRowSums0824_check

end NavierStokes.Nonuniqueness.Exact.November
