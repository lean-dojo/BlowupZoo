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
# The rows `16` to `23` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `16` to `23` add to it?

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

* `forcingRowSums0017` to `forcingRowSums0024`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0017_check` to `forcingRowSums0024_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList002`, `forcingRows_check002`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `17`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0017 : ℕ :=
  computed_nat% (forcingRowSumsAt 17)

/-- The row of the node `17` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0017_check : forcingRowCheckAt 17 forcingRowSums0017 = true := by
  cega

/-- The stored value of the row of the node `18`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0018 : ℕ :=
  computed_nat% (forcingRowSumsAt 18)

/-- The row of the node `18` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0018_check : forcingRowCheckAt 18 forcingRowSums0018 = true := by
  cega

/-- The stored value of the row of the node `19`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0019 : ℕ :=
  computed_nat% (forcingRowSumsAt 19)

/-- The row of the node `19` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0019_check : forcingRowCheckAt 19 forcingRowSums0019 = true := by
  cega

/-- The stored value of the row of the node `20`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0020 : ℕ :=
  computed_nat% (forcingRowSumsAt 20)

/-- The row of the node `20` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0020_check : forcingRowCheckAt 20 forcingRowSums0020 = true := by
  cega

/-- The stored value of the row of the node `21`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0021 : ℕ :=
  computed_nat% (forcingRowSumsAt 21)

/-- The row of the node `21` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0021_check : forcingRowCheckAt 21 forcingRowSums0021 = true := by
  cega

/-- The stored value of the row of the node `22`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0022 : ℕ :=
  computed_nat% (forcingRowSumsAt 22)

/-- The row of the node `22` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0022_check : forcingRowCheckAt 22 forcingRowSums0022 = true := by
  cega

/-- The stored value of the row of the node `23`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0023 : ℕ :=
  computed_nat% (forcingRowSumsAt 23)

/-- The row of the node `23` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0023_check : forcingRowCheckAt 23 forcingRowSums0023 = true := by
  cega

/-- The stored value of the row of the node `24`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0024 : ℕ :=
  computed_nat% (forcingRowSumsAt 24)

/-- The row of the node `24` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0024_check : forcingRowCheckAt 24 forcingRowSums0024 = true := by
  cega

/-- The stored values of the rows `16` to `23`. -/
def forcingRowSumsList002 : List ℕ := [
  forcingRowSums0017, forcingRowSums0018, forcingRowSums0019, forcingRowSums0020,
  forcingRowSums0021, forcingRowSums0022, forcingRowSums0023, forcingRowSums0024]

/-- The rows `16` to `23` pass the kernel check with their stored values. -/
theorem forcingRows_check002 : ∀ r < 8,
    forcingRowCheckAt (16 + r + 1) (forcingRowSumsList002.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0017_check
  · exact forcingRowSums0018_check
  · exact forcingRowSums0019_check
  · exact forcingRowSums0020_check
  · exact forcingRowSums0021_check
  · exact forcingRowSums0022_check
  · exact forcingRowSums0023_check
  · exact forcingRowSums0024_check

end NavierStokes.Nonuniqueness.Exact.November
