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
# The rows `984` to `991` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `984` to `991` add to it?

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

* `forcingRowSums0985` to `forcingRowSums0992`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0985_check` to `forcingRowSums0992_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList123`, `forcingRows_check123`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `985`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0985 : ℕ :=
  computed_nat% (forcingRowSumsAt 985)

/-- The row of the node `985` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0985_check : forcingRowCheckAt 985 forcingRowSums0985 = true := by
  cega

/-- The stored value of the row of the node `986`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0986 : ℕ :=
  computed_nat% (forcingRowSumsAt 986)

/-- The row of the node `986` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0986_check : forcingRowCheckAt 986 forcingRowSums0986 = true := by
  cega

/-- The stored value of the row of the node `987`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0987 : ℕ :=
  computed_nat% (forcingRowSumsAt 987)

/-- The row of the node `987` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0987_check : forcingRowCheckAt 987 forcingRowSums0987 = true := by
  cega

/-- The stored value of the row of the node `988`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0988 : ℕ :=
  computed_nat% (forcingRowSumsAt 988)

/-- The row of the node `988` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0988_check : forcingRowCheckAt 988 forcingRowSums0988 = true := by
  cega

/-- The stored value of the row of the node `989`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0989 : ℕ :=
  computed_nat% (forcingRowSumsAt 989)

/-- The row of the node `989` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0989_check : forcingRowCheckAt 989 forcingRowSums0989 = true := by
  cega

/-- The stored value of the row of the node `990`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0990 : ℕ :=
  computed_nat% (forcingRowSumsAt 990)

/-- The row of the node `990` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0990_check : forcingRowCheckAt 990 forcingRowSums0990 = true := by
  cega

/-- The stored value of the row of the node `991`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0991 : ℕ :=
  computed_nat% (forcingRowSumsAt 991)

/-- The row of the node `991` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0991_check : forcingRowCheckAt 991 forcingRowSums0991 = true := by
  cega

/-- The stored value of the row of the node `992`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0992 : ℕ :=
  computed_nat% (forcingRowSumsAt 992)

/-- The row of the node `992` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0992_check : forcingRowCheckAt 992 forcingRowSums0992 = true := by
  cega

/-- The stored values of the rows `984` to `991`. -/
def forcingRowSumsList123 : List ℕ := [
  forcingRowSums0985, forcingRowSums0986, forcingRowSums0987, forcingRowSums0988,
  forcingRowSums0989, forcingRowSums0990, forcingRowSums0991, forcingRowSums0992]

/-- The rows `984` to `991` pass the kernel check with their stored values. -/
theorem forcingRows_check123 : ∀ r < 8,
    forcingRowCheckAt (984 + r + 1) (forcingRowSumsList123.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0985_check
  · exact forcingRowSums0986_check
  · exact forcingRowSums0987_check
  · exact forcingRowSums0988_check
  · exact forcingRowSums0989_check
  · exact forcingRowSums0990_check
  · exact forcingRowSums0991_check
  · exact forcingRowSums0992_check

end NavierStokes.Nonuniqueness.Exact.November
