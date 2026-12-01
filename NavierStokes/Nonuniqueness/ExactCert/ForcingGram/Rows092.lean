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
# The rows `736` to `743` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `736` to `743` add to it?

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

* `forcingRowSums0737` to `forcingRowSums0744`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0737_check` to `forcingRowSums0744_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList092`, `forcingRows_check092`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `737`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0737 : ℕ :=
  computed_nat% (forcingRowSumsAt 737)

/-- The row of the node `737` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0737_check : forcingRowCheckAt 737 forcingRowSums0737 = true := by
  cega

/-- The stored value of the row of the node `738`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0738 : ℕ :=
  computed_nat% (forcingRowSumsAt 738)

/-- The row of the node `738` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0738_check : forcingRowCheckAt 738 forcingRowSums0738 = true := by
  cega

/-- The stored value of the row of the node `739`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0739 : ℕ :=
  computed_nat% (forcingRowSumsAt 739)

/-- The row of the node `739` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0739_check : forcingRowCheckAt 739 forcingRowSums0739 = true := by
  cega

/-- The stored value of the row of the node `740`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0740 : ℕ :=
  computed_nat% (forcingRowSumsAt 740)

/-- The row of the node `740` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0740_check : forcingRowCheckAt 740 forcingRowSums0740 = true := by
  cega

/-- The stored value of the row of the node `741`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0741 : ℕ :=
  computed_nat% (forcingRowSumsAt 741)

/-- The row of the node `741` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0741_check : forcingRowCheckAt 741 forcingRowSums0741 = true := by
  cega

/-- The stored value of the row of the node `742`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0742 : ℕ :=
  computed_nat% (forcingRowSumsAt 742)

/-- The row of the node `742` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0742_check : forcingRowCheckAt 742 forcingRowSums0742 = true := by
  cega

/-- The stored value of the row of the node `743`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0743 : ℕ :=
  computed_nat% (forcingRowSumsAt 743)

/-- The row of the node `743` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0743_check : forcingRowCheckAt 743 forcingRowSums0743 = true := by
  cega

/-- The stored value of the row of the node `744`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0744 : ℕ :=
  computed_nat% (forcingRowSumsAt 744)

/-- The row of the node `744` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0744_check : forcingRowCheckAt 744 forcingRowSums0744 = true := by
  cega

/-- The stored values of the rows `736` to `743`. -/
def forcingRowSumsList092 : List ℕ := [
  forcingRowSums0737, forcingRowSums0738, forcingRowSums0739, forcingRowSums0740,
  forcingRowSums0741, forcingRowSums0742, forcingRowSums0743, forcingRowSums0744]

/-- The rows `736` to `743` pass the kernel check with their stored values. -/
theorem forcingRows_check092 : ∀ r < 8,
    forcingRowCheckAt (736 + r + 1) (forcingRowSumsList092.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0737_check
  · exact forcingRowSums0738_check
  · exact forcingRowSums0739_check
  · exact forcingRowSums0740_check
  · exact forcingRowSums0741_check
  · exact forcingRowSums0742_check
  · exact forcingRowSums0743_check
  · exact forcingRowSums0744_check

end NavierStokes.Nonuniqueness.Exact.November
