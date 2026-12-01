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
# The rows `1008` to `1015` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1008` to `1015` add to it?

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

* `forcingRowSums1009` to `forcingRowSums1016`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1009_check` to `forcingRowSums1016_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList126`, `forcingRows_check126`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1009`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1009 : ℕ :=
  computed_nat% (forcingRowSumsAt 1009)

/-- The row of the node `1009` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1009_check : forcingRowCheckAt 1009 forcingRowSums1009 = true := by
  cega

/-- The stored value of the row of the node `1010`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1010 : ℕ :=
  computed_nat% (forcingRowSumsAt 1010)

/-- The row of the node `1010` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1010_check : forcingRowCheckAt 1010 forcingRowSums1010 = true := by
  cega

/-- The stored value of the row of the node `1011`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1011 : ℕ :=
  computed_nat% (forcingRowSumsAt 1011)

/-- The row of the node `1011` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1011_check : forcingRowCheckAt 1011 forcingRowSums1011 = true := by
  cega

/-- The stored value of the row of the node `1012`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1012 : ℕ :=
  computed_nat% (forcingRowSumsAt 1012)

/-- The row of the node `1012` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1012_check : forcingRowCheckAt 1012 forcingRowSums1012 = true := by
  cega

/-- The stored value of the row of the node `1013`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1013 : ℕ :=
  computed_nat% (forcingRowSumsAt 1013)

/-- The row of the node `1013` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1013_check : forcingRowCheckAt 1013 forcingRowSums1013 = true := by
  cega

/-- The stored value of the row of the node `1014`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1014 : ℕ :=
  computed_nat% (forcingRowSumsAt 1014)

/-- The row of the node `1014` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1014_check : forcingRowCheckAt 1014 forcingRowSums1014 = true := by
  cega

/-- The stored value of the row of the node `1015`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1015 : ℕ :=
  computed_nat% (forcingRowSumsAt 1015)

/-- The row of the node `1015` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1015_check : forcingRowCheckAt 1015 forcingRowSums1015 = true := by
  cega

/-- The stored value of the row of the node `1016`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1016 : ℕ :=
  computed_nat% (forcingRowSumsAt 1016)

/-- The row of the node `1016` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1016_check : forcingRowCheckAt 1016 forcingRowSums1016 = true := by
  cega

/-- The stored values of the rows `1008` to `1015`. -/
def forcingRowSumsList126 : List ℕ := [
  forcingRowSums1009, forcingRowSums1010, forcingRowSums1011, forcingRowSums1012,
  forcingRowSums1013, forcingRowSums1014, forcingRowSums1015, forcingRowSums1016]

/-- The rows `1008` to `1015` pass the kernel check with their stored values. -/
theorem forcingRows_check126 : ∀ r < 8,
    forcingRowCheckAt (1008 + r + 1) (forcingRowSumsList126.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1009_check
  · exact forcingRowSums1010_check
  · exact forcingRowSums1011_check
  · exact forcingRowSums1012_check
  · exact forcingRowSums1013_check
  · exact forcingRowSums1014_check
  · exact forcingRowSums1015_check
  · exact forcingRowSums1016_check

end NavierStokes.Nonuniqueness.Exact.November
