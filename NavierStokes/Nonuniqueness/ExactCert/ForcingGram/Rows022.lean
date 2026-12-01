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
# The rows `176` to `183` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `176` to `183` add to it?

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

* `forcingRowSums0177` to `forcingRowSums0184`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0177_check` to `forcingRowSums0184_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList022`, `forcingRows_check022`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `177`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0177 : ℕ :=
  computed_nat% (forcingRowSumsAt 177)

/-- The row of the node `177` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0177_check : forcingRowCheckAt 177 forcingRowSums0177 = true := by
  cega

/-- The stored value of the row of the node `178`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0178 : ℕ :=
  computed_nat% (forcingRowSumsAt 178)

/-- The row of the node `178` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0178_check : forcingRowCheckAt 178 forcingRowSums0178 = true := by
  cega

/-- The stored value of the row of the node `179`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0179 : ℕ :=
  computed_nat% (forcingRowSumsAt 179)

/-- The row of the node `179` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0179_check : forcingRowCheckAt 179 forcingRowSums0179 = true := by
  cega

/-- The stored value of the row of the node `180`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0180 : ℕ :=
  computed_nat% (forcingRowSumsAt 180)

/-- The row of the node `180` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0180_check : forcingRowCheckAt 180 forcingRowSums0180 = true := by
  cega

/-- The stored value of the row of the node `181`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0181 : ℕ :=
  computed_nat% (forcingRowSumsAt 181)

/-- The row of the node `181` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0181_check : forcingRowCheckAt 181 forcingRowSums0181 = true := by
  cega

/-- The stored value of the row of the node `182`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0182 : ℕ :=
  computed_nat% (forcingRowSumsAt 182)

/-- The row of the node `182` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0182_check : forcingRowCheckAt 182 forcingRowSums0182 = true := by
  cega

/-- The stored value of the row of the node `183`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0183 : ℕ :=
  computed_nat% (forcingRowSumsAt 183)

/-- The row of the node `183` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0183_check : forcingRowCheckAt 183 forcingRowSums0183 = true := by
  cega

/-- The stored value of the row of the node `184`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0184 : ℕ :=
  computed_nat% (forcingRowSumsAt 184)

/-- The row of the node `184` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0184_check : forcingRowCheckAt 184 forcingRowSums0184 = true := by
  cega

/-- The stored values of the rows `176` to `183`. -/
def forcingRowSumsList022 : List ℕ := [
  forcingRowSums0177, forcingRowSums0178, forcingRowSums0179, forcingRowSums0180,
  forcingRowSums0181, forcingRowSums0182, forcingRowSums0183, forcingRowSums0184]

/-- The rows `176` to `183` pass the kernel check with their stored values. -/
theorem forcingRows_check022 : ∀ r < 8,
    forcingRowCheckAt (176 + r + 1) (forcingRowSumsList022.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0177_check
  · exact forcingRowSums0178_check
  · exact forcingRowSums0179_check
  · exact forcingRowSums0180_check
  · exact forcingRowSums0181_check
  · exact forcingRowSums0182_check
  · exact forcingRowSums0183_check
  · exact forcingRowSums0184_check

end NavierStokes.Nonuniqueness.Exact.November
