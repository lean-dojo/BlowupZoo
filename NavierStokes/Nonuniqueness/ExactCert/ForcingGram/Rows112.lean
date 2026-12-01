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
# The rows `896` to `903` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `896` to `903` add to it?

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

* `forcingRowSums0897` to `forcingRowSums0904`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0897_check` to `forcingRowSums0904_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList112`, `forcingRows_check112`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `897`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0897 : ℕ :=
  computed_nat% (forcingRowSumsAt 897)

/-- The row of the node `897` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0897_check : forcingRowCheckAt 897 forcingRowSums0897 = true := by
  cega

/-- The stored value of the row of the node `898`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0898 : ℕ :=
  computed_nat% (forcingRowSumsAt 898)

/-- The row of the node `898` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0898_check : forcingRowCheckAt 898 forcingRowSums0898 = true := by
  cega

/-- The stored value of the row of the node `899`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0899 : ℕ :=
  computed_nat% (forcingRowSumsAt 899)

/-- The row of the node `899` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0899_check : forcingRowCheckAt 899 forcingRowSums0899 = true := by
  cega

/-- The stored value of the row of the node `900`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0900 : ℕ :=
  computed_nat% (forcingRowSumsAt 900)

/-- The row of the node `900` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0900_check : forcingRowCheckAt 900 forcingRowSums0900 = true := by
  cega

/-- The stored value of the row of the node `901`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0901 : ℕ :=
  computed_nat% (forcingRowSumsAt 901)

/-- The row of the node `901` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0901_check : forcingRowCheckAt 901 forcingRowSums0901 = true := by
  cega

/-- The stored value of the row of the node `902`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0902 : ℕ :=
  computed_nat% (forcingRowSumsAt 902)

/-- The row of the node `902` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0902_check : forcingRowCheckAt 902 forcingRowSums0902 = true := by
  cega

/-- The stored value of the row of the node `903`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0903 : ℕ :=
  computed_nat% (forcingRowSumsAt 903)

/-- The row of the node `903` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0903_check : forcingRowCheckAt 903 forcingRowSums0903 = true := by
  cega

/-- The stored value of the row of the node `904`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0904 : ℕ :=
  computed_nat% (forcingRowSumsAt 904)

/-- The row of the node `904` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0904_check : forcingRowCheckAt 904 forcingRowSums0904 = true := by
  cega

/-- The stored values of the rows `896` to `903`. -/
def forcingRowSumsList112 : List ℕ := [
  forcingRowSums0897, forcingRowSums0898, forcingRowSums0899, forcingRowSums0900,
  forcingRowSums0901, forcingRowSums0902, forcingRowSums0903, forcingRowSums0904]

/-- The rows `896` to `903` pass the kernel check with their stored values. -/
theorem forcingRows_check112 : ∀ r < 8,
    forcingRowCheckAt (896 + r + 1) (forcingRowSumsList112.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0897_check
  · exact forcingRowSums0898_check
  · exact forcingRowSums0899_check
  · exact forcingRowSums0900_check
  · exact forcingRowSums0901_check
  · exact forcingRowSums0902_check
  · exact forcingRowSums0903_check
  · exact forcingRowSums0904_check

end NavierStokes.Nonuniqueness.Exact.November
