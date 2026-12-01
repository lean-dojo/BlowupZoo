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
# The rows `264` to `271` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `264` to `271` add to it?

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

* `forcingRowSums0265` to `forcingRowSums0272`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0265_check` to `forcingRowSums0272_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList033`, `forcingRows_check033`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `265`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0265 : ℕ :=
  computed_nat% (forcingRowSumsAt 265)

/-- The row of the node `265` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0265_check : forcingRowCheckAt 265 forcingRowSums0265 = true := by
  cega

/-- The stored value of the row of the node `266`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0266 : ℕ :=
  computed_nat% (forcingRowSumsAt 266)

/-- The row of the node `266` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0266_check : forcingRowCheckAt 266 forcingRowSums0266 = true := by
  cega

/-- The stored value of the row of the node `267`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0267 : ℕ :=
  computed_nat% (forcingRowSumsAt 267)

/-- The row of the node `267` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0267_check : forcingRowCheckAt 267 forcingRowSums0267 = true := by
  cega

/-- The stored value of the row of the node `268`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0268 : ℕ :=
  computed_nat% (forcingRowSumsAt 268)

/-- The row of the node `268` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0268_check : forcingRowCheckAt 268 forcingRowSums0268 = true := by
  cega

/-- The stored value of the row of the node `269`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0269 : ℕ :=
  computed_nat% (forcingRowSumsAt 269)

/-- The row of the node `269` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0269_check : forcingRowCheckAt 269 forcingRowSums0269 = true := by
  cega

/-- The stored value of the row of the node `270`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0270 : ℕ :=
  computed_nat% (forcingRowSumsAt 270)

/-- The row of the node `270` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0270_check : forcingRowCheckAt 270 forcingRowSums0270 = true := by
  cega

/-- The stored value of the row of the node `271`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0271 : ℕ :=
  computed_nat% (forcingRowSumsAt 271)

/-- The row of the node `271` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0271_check : forcingRowCheckAt 271 forcingRowSums0271 = true := by
  cega

/-- The stored value of the row of the node `272`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0272 : ℕ :=
  computed_nat% (forcingRowSumsAt 272)

/-- The row of the node `272` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0272_check : forcingRowCheckAt 272 forcingRowSums0272 = true := by
  cega

/-- The stored values of the rows `264` to `271`. -/
def forcingRowSumsList033 : List ℕ := [
  forcingRowSums0265, forcingRowSums0266, forcingRowSums0267, forcingRowSums0268,
  forcingRowSums0269, forcingRowSums0270, forcingRowSums0271, forcingRowSums0272]

/-- The rows `264` to `271` pass the kernel check with their stored values. -/
theorem forcingRows_check033 : ∀ r < 8,
    forcingRowCheckAt (264 + r + 1) (forcingRowSumsList033.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0265_check
  · exact forcingRowSums0266_check
  · exact forcingRowSums0267_check
  · exact forcingRowSums0268_check
  · exact forcingRowSums0269_check
  · exact forcingRowSums0270_check
  · exact forcingRowSums0271_check
  · exact forcingRowSums0272_check

end NavierStokes.Nonuniqueness.Exact.November
