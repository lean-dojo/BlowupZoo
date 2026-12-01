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
# The rows `704` to `711` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `704` to `711` add to it?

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

* `forcingRowSums0705` to `forcingRowSums0712`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0705_check` to `forcingRowSums0712_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList088`, `forcingRows_check088`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `705`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0705 : ℕ :=
  computed_nat% (forcingRowSumsAt 705)

/-- The row of the node `705` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0705_check : forcingRowCheckAt 705 forcingRowSums0705 = true := by
  cega

/-- The stored value of the row of the node `706`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0706 : ℕ :=
  computed_nat% (forcingRowSumsAt 706)

/-- The row of the node `706` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0706_check : forcingRowCheckAt 706 forcingRowSums0706 = true := by
  cega

/-- The stored value of the row of the node `707`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0707 : ℕ :=
  computed_nat% (forcingRowSumsAt 707)

/-- The row of the node `707` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0707_check : forcingRowCheckAt 707 forcingRowSums0707 = true := by
  cega

/-- The stored value of the row of the node `708`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0708 : ℕ :=
  computed_nat% (forcingRowSumsAt 708)

/-- The row of the node `708` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0708_check : forcingRowCheckAt 708 forcingRowSums0708 = true := by
  cega

/-- The stored value of the row of the node `709`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0709 : ℕ :=
  computed_nat% (forcingRowSumsAt 709)

/-- The row of the node `709` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0709_check : forcingRowCheckAt 709 forcingRowSums0709 = true := by
  cega

/-- The stored value of the row of the node `710`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0710 : ℕ :=
  computed_nat% (forcingRowSumsAt 710)

/-- The row of the node `710` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0710_check : forcingRowCheckAt 710 forcingRowSums0710 = true := by
  cega

/-- The stored value of the row of the node `711`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0711 : ℕ :=
  computed_nat% (forcingRowSumsAt 711)

/-- The row of the node `711` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0711_check : forcingRowCheckAt 711 forcingRowSums0711 = true := by
  cega

/-- The stored value of the row of the node `712`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0712 : ℕ :=
  computed_nat% (forcingRowSumsAt 712)

/-- The row of the node `712` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0712_check : forcingRowCheckAt 712 forcingRowSums0712 = true := by
  cega

/-- The stored values of the rows `704` to `711`. -/
def forcingRowSumsList088 : List ℕ := [
  forcingRowSums0705, forcingRowSums0706, forcingRowSums0707, forcingRowSums0708,
  forcingRowSums0709, forcingRowSums0710, forcingRowSums0711, forcingRowSums0712]

/-- The rows `704` to `711` pass the kernel check with their stored values. -/
theorem forcingRows_check088 : ∀ r < 8,
    forcingRowCheckAt (704 + r + 1) (forcingRowSumsList088.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0705_check
  · exact forcingRowSums0706_check
  · exact forcingRowSums0707_check
  · exact forcingRowSums0708_check
  · exact forcingRowSums0709_check
  · exact forcingRowSums0710_check
  · exact forcingRowSums0711_check
  · exact forcingRowSums0712_check

end NavierStokes.Nonuniqueness.Exact.November
