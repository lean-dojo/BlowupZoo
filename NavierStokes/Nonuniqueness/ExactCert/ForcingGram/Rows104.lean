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
# The rows `832` to `839` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `832` to `839` add to it?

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

* `forcingRowSums0833` to `forcingRowSums0840`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0833_check` to `forcingRowSums0840_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList104`, `forcingRows_check104`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `833`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0833 : ℕ :=
  computed_nat% (forcingRowSumsAt 833)

/-- The row of the node `833` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0833_check : forcingRowCheckAt 833 forcingRowSums0833 = true := by
  cega

/-- The stored value of the row of the node `834`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0834 : ℕ :=
  computed_nat% (forcingRowSumsAt 834)

/-- The row of the node `834` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0834_check : forcingRowCheckAt 834 forcingRowSums0834 = true := by
  cega

/-- The stored value of the row of the node `835`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0835 : ℕ :=
  computed_nat% (forcingRowSumsAt 835)

/-- The row of the node `835` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0835_check : forcingRowCheckAt 835 forcingRowSums0835 = true := by
  cega

/-- The stored value of the row of the node `836`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0836 : ℕ :=
  computed_nat% (forcingRowSumsAt 836)

/-- The row of the node `836` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0836_check : forcingRowCheckAt 836 forcingRowSums0836 = true := by
  cega

/-- The stored value of the row of the node `837`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0837 : ℕ :=
  computed_nat% (forcingRowSumsAt 837)

/-- The row of the node `837` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0837_check : forcingRowCheckAt 837 forcingRowSums0837 = true := by
  cega

/-- The stored value of the row of the node `838`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0838 : ℕ :=
  computed_nat% (forcingRowSumsAt 838)

/-- The row of the node `838` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0838_check : forcingRowCheckAt 838 forcingRowSums0838 = true := by
  cega

/-- The stored value of the row of the node `839`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0839 : ℕ :=
  computed_nat% (forcingRowSumsAt 839)

/-- The row of the node `839` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0839_check : forcingRowCheckAt 839 forcingRowSums0839 = true := by
  cega

/-- The stored value of the row of the node `840`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0840 : ℕ :=
  computed_nat% (forcingRowSumsAt 840)

/-- The row of the node `840` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0840_check : forcingRowCheckAt 840 forcingRowSums0840 = true := by
  cega

/-- The stored values of the rows `832` to `839`. -/
def forcingRowSumsList104 : List ℕ := [
  forcingRowSums0833, forcingRowSums0834, forcingRowSums0835, forcingRowSums0836,
  forcingRowSums0837, forcingRowSums0838, forcingRowSums0839, forcingRowSums0840]

/-- The rows `832` to `839` pass the kernel check with their stored values. -/
theorem forcingRows_check104 : ∀ r < 8,
    forcingRowCheckAt (832 + r + 1) (forcingRowSumsList104.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0833_check
  · exact forcingRowSums0834_check
  · exact forcingRowSums0835_check
  · exact forcingRowSums0836_check
  · exact forcingRowSums0837_check
  · exact forcingRowSums0838_check
  · exact forcingRowSums0839_check
  · exact forcingRowSums0840_check

end NavierStokes.Nonuniqueness.Exact.November
