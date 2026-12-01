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
# The rows `976` to `983` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `976` to `983` add to it?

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

* `forcingRowSums0977` to `forcingRowSums0984`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0977_check` to `forcingRowSums0984_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList122`, `forcingRows_check122`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `977`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0977 : ℕ :=
  computed_nat% (forcingRowSumsAt 977)

/-- The row of the node `977` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0977_check : forcingRowCheckAt 977 forcingRowSums0977 = true := by
  cega

/-- The stored value of the row of the node `978`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0978 : ℕ :=
  computed_nat% (forcingRowSumsAt 978)

/-- The row of the node `978` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0978_check : forcingRowCheckAt 978 forcingRowSums0978 = true := by
  cega

/-- The stored value of the row of the node `979`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0979 : ℕ :=
  computed_nat% (forcingRowSumsAt 979)

/-- The row of the node `979` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0979_check : forcingRowCheckAt 979 forcingRowSums0979 = true := by
  cega

/-- The stored value of the row of the node `980`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0980 : ℕ :=
  computed_nat% (forcingRowSumsAt 980)

/-- The row of the node `980` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0980_check : forcingRowCheckAt 980 forcingRowSums0980 = true := by
  cega

/-- The stored value of the row of the node `981`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0981 : ℕ :=
  computed_nat% (forcingRowSumsAt 981)

/-- The row of the node `981` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0981_check : forcingRowCheckAt 981 forcingRowSums0981 = true := by
  cega

/-- The stored value of the row of the node `982`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0982 : ℕ :=
  computed_nat% (forcingRowSumsAt 982)

/-- The row of the node `982` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0982_check : forcingRowCheckAt 982 forcingRowSums0982 = true := by
  cega

/-- The stored value of the row of the node `983`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0983 : ℕ :=
  computed_nat% (forcingRowSumsAt 983)

/-- The row of the node `983` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0983_check : forcingRowCheckAt 983 forcingRowSums0983 = true := by
  cega

/-- The stored value of the row of the node `984`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0984 : ℕ :=
  computed_nat% (forcingRowSumsAt 984)

/-- The row of the node `984` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0984_check : forcingRowCheckAt 984 forcingRowSums0984 = true := by
  cega

/-- The stored values of the rows `976` to `983`. -/
def forcingRowSumsList122 : List ℕ := [
  forcingRowSums0977, forcingRowSums0978, forcingRowSums0979, forcingRowSums0980,
  forcingRowSums0981, forcingRowSums0982, forcingRowSums0983, forcingRowSums0984]

/-- The rows `976` to `983` pass the kernel check with their stored values. -/
theorem forcingRows_check122 : ∀ r < 8,
    forcingRowCheckAt (976 + r + 1) (forcingRowSumsList122.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0977_check
  · exact forcingRowSums0978_check
  · exact forcingRowSums0979_check
  · exact forcingRowSums0980_check
  · exact forcingRowSums0981_check
  · exact forcingRowSums0982_check
  · exact forcingRowSums0983_check
  · exact forcingRowSums0984_check

end NavierStokes.Nonuniqueness.Exact.November
