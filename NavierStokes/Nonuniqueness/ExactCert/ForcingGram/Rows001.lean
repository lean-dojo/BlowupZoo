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
# The rows `8` to `15` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `8` to `15` add to it?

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

* `forcingRowSums0009` to `forcingRowSums0016`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0009_check` to `forcingRowSums0016_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList001`, `forcingRows_check001`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `9`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0009 : ℕ :=
  computed_nat% (forcingRowSumsAt 9)

/-- The row of the node `9` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0009_check : forcingRowCheckAt 9 forcingRowSums0009 = true := by
  cega

/-- The stored value of the row of the node `10`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0010 : ℕ :=
  computed_nat% (forcingRowSumsAt 10)

/-- The row of the node `10` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0010_check : forcingRowCheckAt 10 forcingRowSums0010 = true := by
  cega

/-- The stored value of the row of the node `11`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0011 : ℕ :=
  computed_nat% (forcingRowSumsAt 11)

/-- The row of the node `11` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0011_check : forcingRowCheckAt 11 forcingRowSums0011 = true := by
  cega

/-- The stored value of the row of the node `12`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0012 : ℕ :=
  computed_nat% (forcingRowSumsAt 12)

/-- The row of the node `12` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0012_check : forcingRowCheckAt 12 forcingRowSums0012 = true := by
  cega

/-- The stored value of the row of the node `13`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0013 : ℕ :=
  computed_nat% (forcingRowSumsAt 13)

/-- The row of the node `13` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0013_check : forcingRowCheckAt 13 forcingRowSums0013 = true := by
  cega

/-- The stored value of the row of the node `14`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0014 : ℕ :=
  computed_nat% (forcingRowSumsAt 14)

/-- The row of the node `14` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0014_check : forcingRowCheckAt 14 forcingRowSums0014 = true := by
  cega

/-- The stored value of the row of the node `15`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0015 : ℕ :=
  computed_nat% (forcingRowSumsAt 15)

/-- The row of the node `15` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0015_check : forcingRowCheckAt 15 forcingRowSums0015 = true := by
  cega

/-- The stored value of the row of the node `16`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0016 : ℕ :=
  computed_nat% (forcingRowSumsAt 16)

/-- The row of the node `16` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0016_check : forcingRowCheckAt 16 forcingRowSums0016 = true := by
  cega

/-- The stored values of the rows `8` to `15`. -/
def forcingRowSumsList001 : List ℕ := [
  forcingRowSums0009, forcingRowSums0010, forcingRowSums0011, forcingRowSums0012,
  forcingRowSums0013, forcingRowSums0014, forcingRowSums0015, forcingRowSums0016]

/-- The rows `8` to `15` pass the kernel check with their stored values. -/
theorem forcingRows_check001 : ∀ r < 8,
    forcingRowCheckAt (8 + r + 1) (forcingRowSumsList001.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0009_check
  · exact forcingRowSums0010_check
  · exact forcingRowSums0011_check
  · exact forcingRowSums0012_check
  · exact forcingRowSums0013_check
  · exact forcingRowSums0014_check
  · exact forcingRowSums0015_check
  · exact forcingRowSums0016_check

end NavierStokes.Nonuniqueness.Exact.November
