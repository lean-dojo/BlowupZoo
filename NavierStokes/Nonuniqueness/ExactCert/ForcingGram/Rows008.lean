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
# The rows `64` to `71` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `64` to `71` add to it?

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

* `forcingRowSums0065` to `forcingRowSums0072`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0065_check` to `forcingRowSums0072_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList008`, `forcingRows_check008`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `65`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0065 : ℕ :=
  computed_nat% (forcingRowSumsAt 65)

/-- The row of the node `65` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0065_check : forcingRowCheckAt 65 forcingRowSums0065 = true := by
  cega

/-- The stored value of the row of the node `66`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0066 : ℕ :=
  computed_nat% (forcingRowSumsAt 66)

/-- The row of the node `66` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0066_check : forcingRowCheckAt 66 forcingRowSums0066 = true := by
  cega

/-- The stored value of the row of the node `67`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0067 : ℕ :=
  computed_nat% (forcingRowSumsAt 67)

/-- The row of the node `67` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0067_check : forcingRowCheckAt 67 forcingRowSums0067 = true := by
  cega

/-- The stored value of the row of the node `68`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0068 : ℕ :=
  computed_nat% (forcingRowSumsAt 68)

/-- The row of the node `68` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0068_check : forcingRowCheckAt 68 forcingRowSums0068 = true := by
  cega

/-- The stored value of the row of the node `69`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0069 : ℕ :=
  computed_nat% (forcingRowSumsAt 69)

/-- The row of the node `69` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0069_check : forcingRowCheckAt 69 forcingRowSums0069 = true := by
  cega

/-- The stored value of the row of the node `70`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0070 : ℕ :=
  computed_nat% (forcingRowSumsAt 70)

/-- The row of the node `70` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0070_check : forcingRowCheckAt 70 forcingRowSums0070 = true := by
  cega

/-- The stored value of the row of the node `71`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0071 : ℕ :=
  computed_nat% (forcingRowSumsAt 71)

/-- The row of the node `71` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0071_check : forcingRowCheckAt 71 forcingRowSums0071 = true := by
  cega

/-- The stored value of the row of the node `72`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0072 : ℕ :=
  computed_nat% (forcingRowSumsAt 72)

/-- The row of the node `72` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0072_check : forcingRowCheckAt 72 forcingRowSums0072 = true := by
  cega

/-- The stored values of the rows `64` to `71`. -/
def forcingRowSumsList008 : List ℕ := [
  forcingRowSums0065, forcingRowSums0066, forcingRowSums0067, forcingRowSums0068,
  forcingRowSums0069, forcingRowSums0070, forcingRowSums0071, forcingRowSums0072]

/-- The rows `64` to `71` pass the kernel check with their stored values. -/
theorem forcingRows_check008 : ∀ r < 8,
    forcingRowCheckAt (64 + r + 1) (forcingRowSumsList008.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0065_check
  · exact forcingRowSums0066_check
  · exact forcingRowSums0067_check
  · exact forcingRowSums0068_check
  · exact forcingRowSums0069_check
  · exact forcingRowSums0070_check
  · exact forcingRowSums0071_check
  · exact forcingRowSums0072_check

end NavierStokes.Nonuniqueness.Exact.November
