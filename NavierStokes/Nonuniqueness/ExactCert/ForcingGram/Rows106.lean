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
# The rows `848` to `855` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `848` to `855` add to it?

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

* `forcingRowSums0849` to `forcingRowSums0856`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0849_check` to `forcingRowSums0856_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList106`, `forcingRows_check106`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `849`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0849 : ℕ :=
  computed_nat% (forcingRowSumsAt 849)

/-- The row of the node `849` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0849_check : forcingRowCheckAt 849 forcingRowSums0849 = true := by
  cega

/-- The stored value of the row of the node `850`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0850 : ℕ :=
  computed_nat% (forcingRowSumsAt 850)

/-- The row of the node `850` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0850_check : forcingRowCheckAt 850 forcingRowSums0850 = true := by
  cega

/-- The stored value of the row of the node `851`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0851 : ℕ :=
  computed_nat% (forcingRowSumsAt 851)

/-- The row of the node `851` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0851_check : forcingRowCheckAt 851 forcingRowSums0851 = true := by
  cega

/-- The stored value of the row of the node `852`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0852 : ℕ :=
  computed_nat% (forcingRowSumsAt 852)

/-- The row of the node `852` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0852_check : forcingRowCheckAt 852 forcingRowSums0852 = true := by
  cega

/-- The stored value of the row of the node `853`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0853 : ℕ :=
  computed_nat% (forcingRowSumsAt 853)

/-- The row of the node `853` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0853_check : forcingRowCheckAt 853 forcingRowSums0853 = true := by
  cega

/-- The stored value of the row of the node `854`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0854 : ℕ :=
  computed_nat% (forcingRowSumsAt 854)

/-- The row of the node `854` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0854_check : forcingRowCheckAt 854 forcingRowSums0854 = true := by
  cega

/-- The stored value of the row of the node `855`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0855 : ℕ :=
  computed_nat% (forcingRowSumsAt 855)

/-- The row of the node `855` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0855_check : forcingRowCheckAt 855 forcingRowSums0855 = true := by
  cega

/-- The stored value of the row of the node `856`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0856 : ℕ :=
  computed_nat% (forcingRowSumsAt 856)

/-- The row of the node `856` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0856_check : forcingRowCheckAt 856 forcingRowSums0856 = true := by
  cega

/-- The stored values of the rows `848` to `855`. -/
def forcingRowSumsList106 : List ℕ := [
  forcingRowSums0849, forcingRowSums0850, forcingRowSums0851, forcingRowSums0852,
  forcingRowSums0853, forcingRowSums0854, forcingRowSums0855, forcingRowSums0856]

/-- The rows `848` to `855` pass the kernel check with their stored values. -/
theorem forcingRows_check106 : ∀ r < 8,
    forcingRowCheckAt (848 + r + 1) (forcingRowSumsList106.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0849_check
  · exact forcingRowSums0850_check
  · exact forcingRowSums0851_check
  · exact forcingRowSums0852_check
  · exact forcingRowSums0853_check
  · exact forcingRowSums0854_check
  · exact forcingRowSums0855_check
  · exact forcingRowSums0856_check

end NavierStokes.Nonuniqueness.Exact.November
