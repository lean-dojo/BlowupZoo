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
# The rows `856` to `863` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `856` to `863` add to it?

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

* `forcingRowSums0857` to `forcingRowSums0864`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0857_check` to `forcingRowSums0864_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList107`, `forcingRows_check107`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `857`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0857 : ℕ :=
  computed_nat% (forcingRowSumsAt 857)

/-- The row of the node `857` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0857_check : forcingRowCheckAt 857 forcingRowSums0857 = true := by
  cega

/-- The stored value of the row of the node `858`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0858 : ℕ :=
  computed_nat% (forcingRowSumsAt 858)

/-- The row of the node `858` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0858_check : forcingRowCheckAt 858 forcingRowSums0858 = true := by
  cega

/-- The stored value of the row of the node `859`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0859 : ℕ :=
  computed_nat% (forcingRowSumsAt 859)

/-- The row of the node `859` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0859_check : forcingRowCheckAt 859 forcingRowSums0859 = true := by
  cega

/-- The stored value of the row of the node `860`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0860 : ℕ :=
  computed_nat% (forcingRowSumsAt 860)

/-- The row of the node `860` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0860_check : forcingRowCheckAt 860 forcingRowSums0860 = true := by
  cega

/-- The stored value of the row of the node `861`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0861 : ℕ :=
  computed_nat% (forcingRowSumsAt 861)

/-- The row of the node `861` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0861_check : forcingRowCheckAt 861 forcingRowSums0861 = true := by
  cega

/-- The stored value of the row of the node `862`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0862 : ℕ :=
  computed_nat% (forcingRowSumsAt 862)

/-- The row of the node `862` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0862_check : forcingRowCheckAt 862 forcingRowSums0862 = true := by
  cega

/-- The stored value of the row of the node `863`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0863 : ℕ :=
  computed_nat% (forcingRowSumsAt 863)

/-- The row of the node `863` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0863_check : forcingRowCheckAt 863 forcingRowSums0863 = true := by
  cega

/-- The stored value of the row of the node `864`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0864 : ℕ :=
  computed_nat% (forcingRowSumsAt 864)

/-- The row of the node `864` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0864_check : forcingRowCheckAt 864 forcingRowSums0864 = true := by
  cega

/-- The stored values of the rows `856` to `863`. -/
def forcingRowSumsList107 : List ℕ := [
  forcingRowSums0857, forcingRowSums0858, forcingRowSums0859, forcingRowSums0860,
  forcingRowSums0861, forcingRowSums0862, forcingRowSums0863, forcingRowSums0864]

/-- The rows `856` to `863` pass the kernel check with their stored values. -/
theorem forcingRows_check107 : ∀ r < 8,
    forcingRowCheckAt (856 + r + 1) (forcingRowSumsList107.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0857_check
  · exact forcingRowSums0858_check
  · exact forcingRowSums0859_check
  · exact forcingRowSums0860_check
  · exact forcingRowSums0861_check
  · exact forcingRowSums0862_check
  · exact forcingRowSums0863_check
  · exact forcingRowSums0864_check

end NavierStokes.Nonuniqueness.Exact.November
