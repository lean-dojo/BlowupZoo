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
# The rows `184` to `191` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `184` to `191` add to it?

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

* `forcingRowSums0185` to `forcingRowSums0192`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0185_check` to `forcingRowSums0192_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList023`, `forcingRows_check023`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `185`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0185 : ℕ :=
  computed_nat% (forcingRowSumsAt 185)

/-- The row of the node `185` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0185_check : forcingRowCheckAt 185 forcingRowSums0185 = true := by
  cega

/-- The stored value of the row of the node `186`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0186 : ℕ :=
  computed_nat% (forcingRowSumsAt 186)

/-- The row of the node `186` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0186_check : forcingRowCheckAt 186 forcingRowSums0186 = true := by
  cega

/-- The stored value of the row of the node `187`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0187 : ℕ :=
  computed_nat% (forcingRowSumsAt 187)

/-- The row of the node `187` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0187_check : forcingRowCheckAt 187 forcingRowSums0187 = true := by
  cega

/-- The stored value of the row of the node `188`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0188 : ℕ :=
  computed_nat% (forcingRowSumsAt 188)

/-- The row of the node `188` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0188_check : forcingRowCheckAt 188 forcingRowSums0188 = true := by
  cega

/-- The stored value of the row of the node `189`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0189 : ℕ :=
  computed_nat% (forcingRowSumsAt 189)

/-- The row of the node `189` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0189_check : forcingRowCheckAt 189 forcingRowSums0189 = true := by
  cega

/-- The stored value of the row of the node `190`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0190 : ℕ :=
  computed_nat% (forcingRowSumsAt 190)

/-- The row of the node `190` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0190_check : forcingRowCheckAt 190 forcingRowSums0190 = true := by
  cega

/-- The stored value of the row of the node `191`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0191 : ℕ :=
  computed_nat% (forcingRowSumsAt 191)

/-- The row of the node `191` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0191_check : forcingRowCheckAt 191 forcingRowSums0191 = true := by
  cega

/-- The stored value of the row of the node `192`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0192 : ℕ :=
  computed_nat% (forcingRowSumsAt 192)

/-- The row of the node `192` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0192_check : forcingRowCheckAt 192 forcingRowSums0192 = true := by
  cega

/-- The stored values of the rows `184` to `191`. -/
def forcingRowSumsList023 : List ℕ := [
  forcingRowSums0185, forcingRowSums0186, forcingRowSums0187, forcingRowSums0188,
  forcingRowSums0189, forcingRowSums0190, forcingRowSums0191, forcingRowSums0192]

/-- The rows `184` to `191` pass the kernel check with their stored values. -/
theorem forcingRows_check023 : ∀ r < 8,
    forcingRowCheckAt (184 + r + 1) (forcingRowSumsList023.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0185_check
  · exact forcingRowSums0186_check
  · exact forcingRowSums0187_check
  · exact forcingRowSums0188_check
  · exact forcingRowSums0189_check
  · exact forcingRowSums0190_check
  · exact forcingRowSums0191_check
  · exact forcingRowSums0192_check

end NavierStokes.Nonuniqueness.Exact.November
