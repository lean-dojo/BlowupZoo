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
# The rows `968` to `975` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `968` to `975` add to it?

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

* `forcingRowSums0969` to `forcingRowSums0976`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0969_check` to `forcingRowSums0976_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList121`, `forcingRows_check121`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `969`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0969 : ℕ :=
  computed_nat% (forcingRowSumsAt 969)

/-- The row of the node `969` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0969_check : forcingRowCheckAt 969 forcingRowSums0969 = true := by
  cega

/-- The stored value of the row of the node `970`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0970 : ℕ :=
  computed_nat% (forcingRowSumsAt 970)

/-- The row of the node `970` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0970_check : forcingRowCheckAt 970 forcingRowSums0970 = true := by
  cega

/-- The stored value of the row of the node `971`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0971 : ℕ :=
  computed_nat% (forcingRowSumsAt 971)

/-- The row of the node `971` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0971_check : forcingRowCheckAt 971 forcingRowSums0971 = true := by
  cega

/-- The stored value of the row of the node `972`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0972 : ℕ :=
  computed_nat% (forcingRowSumsAt 972)

/-- The row of the node `972` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0972_check : forcingRowCheckAt 972 forcingRowSums0972 = true := by
  cega

/-- The stored value of the row of the node `973`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0973 : ℕ :=
  computed_nat% (forcingRowSumsAt 973)

/-- The row of the node `973` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0973_check : forcingRowCheckAt 973 forcingRowSums0973 = true := by
  cega

/-- The stored value of the row of the node `974`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0974 : ℕ :=
  computed_nat% (forcingRowSumsAt 974)

/-- The row of the node `974` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0974_check : forcingRowCheckAt 974 forcingRowSums0974 = true := by
  cega

/-- The stored value of the row of the node `975`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0975 : ℕ :=
  computed_nat% (forcingRowSumsAt 975)

/-- The row of the node `975` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0975_check : forcingRowCheckAt 975 forcingRowSums0975 = true := by
  cega

/-- The stored value of the row of the node `976`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0976 : ℕ :=
  computed_nat% (forcingRowSumsAt 976)

/-- The row of the node `976` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0976_check : forcingRowCheckAt 976 forcingRowSums0976 = true := by
  cega

/-- The stored values of the rows `968` to `975`. -/
def forcingRowSumsList121 : List ℕ := [
  forcingRowSums0969, forcingRowSums0970, forcingRowSums0971, forcingRowSums0972,
  forcingRowSums0973, forcingRowSums0974, forcingRowSums0975, forcingRowSums0976]

/-- The rows `968` to `975` pass the kernel check with their stored values. -/
theorem forcingRows_check121 : ∀ r < 8,
    forcingRowCheckAt (968 + r + 1) (forcingRowSumsList121.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0969_check
  · exact forcingRowSums0970_check
  · exact forcingRowSums0971_check
  · exact forcingRowSums0972_check
  · exact forcingRowSums0973_check
  · exact forcingRowSums0974_check
  · exact forcingRowSums0975_check
  · exact forcingRowSums0976_check

end NavierStokes.Nonuniqueness.Exact.November
