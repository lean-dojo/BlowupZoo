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
# The rows `912` to `919` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `912` to `919` add to it?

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

* `forcingRowSums0913` to `forcingRowSums0920`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0913_check` to `forcingRowSums0920_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList114`, `forcingRows_check114`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `913`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0913 : ℕ :=
  computed_nat% (forcingRowSumsAt 913)

/-- The row of the node `913` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0913_check : forcingRowCheckAt 913 forcingRowSums0913 = true := by
  cega

/-- The stored value of the row of the node `914`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0914 : ℕ :=
  computed_nat% (forcingRowSumsAt 914)

/-- The row of the node `914` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0914_check : forcingRowCheckAt 914 forcingRowSums0914 = true := by
  cega

/-- The stored value of the row of the node `915`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0915 : ℕ :=
  computed_nat% (forcingRowSumsAt 915)

/-- The row of the node `915` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0915_check : forcingRowCheckAt 915 forcingRowSums0915 = true := by
  cega

/-- The stored value of the row of the node `916`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0916 : ℕ :=
  computed_nat% (forcingRowSumsAt 916)

/-- The row of the node `916` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0916_check : forcingRowCheckAt 916 forcingRowSums0916 = true := by
  cega

/-- The stored value of the row of the node `917`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0917 : ℕ :=
  computed_nat% (forcingRowSumsAt 917)

/-- The row of the node `917` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0917_check : forcingRowCheckAt 917 forcingRowSums0917 = true := by
  cega

/-- The stored value of the row of the node `918`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0918 : ℕ :=
  computed_nat% (forcingRowSumsAt 918)

/-- The row of the node `918` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0918_check : forcingRowCheckAt 918 forcingRowSums0918 = true := by
  cega

/-- The stored value of the row of the node `919`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0919 : ℕ :=
  computed_nat% (forcingRowSumsAt 919)

/-- The row of the node `919` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0919_check : forcingRowCheckAt 919 forcingRowSums0919 = true := by
  cega

/-- The stored value of the row of the node `920`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0920 : ℕ :=
  computed_nat% (forcingRowSumsAt 920)

/-- The row of the node `920` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0920_check : forcingRowCheckAt 920 forcingRowSums0920 = true := by
  cega

/-- The stored values of the rows `912` to `919`. -/
def forcingRowSumsList114 : List ℕ := [
  forcingRowSums0913, forcingRowSums0914, forcingRowSums0915, forcingRowSums0916,
  forcingRowSums0917, forcingRowSums0918, forcingRowSums0919, forcingRowSums0920]

/-- The rows `912` to `919` pass the kernel check with their stored values. -/
theorem forcingRows_check114 : ∀ r < 8,
    forcingRowCheckAt (912 + r + 1) (forcingRowSumsList114.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0913_check
  · exact forcingRowSums0914_check
  · exact forcingRowSums0915_check
  · exact forcingRowSums0916_check
  · exact forcingRowSums0917_check
  · exact forcingRowSums0918_check
  · exact forcingRowSums0919_check
  · exact forcingRowSums0920_check

end NavierStokes.Nonuniqueness.Exact.November
