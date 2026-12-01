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
# The rows `944` to `951` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `944` to `951` add to it?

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

* `forcingRowSums0945` to `forcingRowSums0952`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0945_check` to `forcingRowSums0952_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList118`, `forcingRows_check118`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `945`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0945 : ℕ :=
  computed_nat% (forcingRowSumsAt 945)

/-- The row of the node `945` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0945_check : forcingRowCheckAt 945 forcingRowSums0945 = true := by
  cega

/-- The stored value of the row of the node `946`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0946 : ℕ :=
  computed_nat% (forcingRowSumsAt 946)

/-- The row of the node `946` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0946_check : forcingRowCheckAt 946 forcingRowSums0946 = true := by
  cega

/-- The stored value of the row of the node `947`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0947 : ℕ :=
  computed_nat% (forcingRowSumsAt 947)

/-- The row of the node `947` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0947_check : forcingRowCheckAt 947 forcingRowSums0947 = true := by
  cega

/-- The stored value of the row of the node `948`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0948 : ℕ :=
  computed_nat% (forcingRowSumsAt 948)

/-- The row of the node `948` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0948_check : forcingRowCheckAt 948 forcingRowSums0948 = true := by
  cega

/-- The stored value of the row of the node `949`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0949 : ℕ :=
  computed_nat% (forcingRowSumsAt 949)

/-- The row of the node `949` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0949_check : forcingRowCheckAt 949 forcingRowSums0949 = true := by
  cega

/-- The stored value of the row of the node `950`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0950 : ℕ :=
  computed_nat% (forcingRowSumsAt 950)

/-- The row of the node `950` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0950_check : forcingRowCheckAt 950 forcingRowSums0950 = true := by
  cega

/-- The stored value of the row of the node `951`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0951 : ℕ :=
  computed_nat% (forcingRowSumsAt 951)

/-- The row of the node `951` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0951_check : forcingRowCheckAt 951 forcingRowSums0951 = true := by
  cega

/-- The stored value of the row of the node `952`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0952 : ℕ :=
  computed_nat% (forcingRowSumsAt 952)

/-- The row of the node `952` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0952_check : forcingRowCheckAt 952 forcingRowSums0952 = true := by
  cega

/-- The stored values of the rows `944` to `951`. -/
def forcingRowSumsList118 : List ℕ := [
  forcingRowSums0945, forcingRowSums0946, forcingRowSums0947, forcingRowSums0948,
  forcingRowSums0949, forcingRowSums0950, forcingRowSums0951, forcingRowSums0952]

/-- The rows `944` to `951` pass the kernel check with their stored values. -/
theorem forcingRows_check118 : ∀ r < 8,
    forcingRowCheckAt (944 + r + 1) (forcingRowSumsList118.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0945_check
  · exact forcingRowSums0946_check
  · exact forcingRowSums0947_check
  · exact forcingRowSums0948_check
  · exact forcingRowSums0949_check
  · exact forcingRowSums0950_check
  · exact forcingRowSums0951_check
  · exact forcingRowSums0952_check

end NavierStokes.Nonuniqueness.Exact.November
