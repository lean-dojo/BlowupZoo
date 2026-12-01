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
# The rows `728` to `735` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `728` to `735` add to it?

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

* `forcingRowSums0729` to `forcingRowSums0736`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0729_check` to `forcingRowSums0736_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList091`, `forcingRows_check091`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `729`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0729 : ℕ :=
  computed_nat% (forcingRowSumsAt 729)

/-- The row of the node `729` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0729_check : forcingRowCheckAt 729 forcingRowSums0729 = true := by
  cega

/-- The stored value of the row of the node `730`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0730 : ℕ :=
  computed_nat% (forcingRowSumsAt 730)

/-- The row of the node `730` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0730_check : forcingRowCheckAt 730 forcingRowSums0730 = true := by
  cega

/-- The stored value of the row of the node `731`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0731 : ℕ :=
  computed_nat% (forcingRowSumsAt 731)

/-- The row of the node `731` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0731_check : forcingRowCheckAt 731 forcingRowSums0731 = true := by
  cega

/-- The stored value of the row of the node `732`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0732 : ℕ :=
  computed_nat% (forcingRowSumsAt 732)

/-- The row of the node `732` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0732_check : forcingRowCheckAt 732 forcingRowSums0732 = true := by
  cega

/-- The stored value of the row of the node `733`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0733 : ℕ :=
  computed_nat% (forcingRowSumsAt 733)

/-- The row of the node `733` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0733_check : forcingRowCheckAt 733 forcingRowSums0733 = true := by
  cega

/-- The stored value of the row of the node `734`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0734 : ℕ :=
  computed_nat% (forcingRowSumsAt 734)

/-- The row of the node `734` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0734_check : forcingRowCheckAt 734 forcingRowSums0734 = true := by
  cega

/-- The stored value of the row of the node `735`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0735 : ℕ :=
  computed_nat% (forcingRowSumsAt 735)

/-- The row of the node `735` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0735_check : forcingRowCheckAt 735 forcingRowSums0735 = true := by
  cega

/-- The stored value of the row of the node `736`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0736 : ℕ :=
  computed_nat% (forcingRowSumsAt 736)

/-- The row of the node `736` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0736_check : forcingRowCheckAt 736 forcingRowSums0736 = true := by
  cega

/-- The stored values of the rows `728` to `735`. -/
def forcingRowSumsList091 : List ℕ := [
  forcingRowSums0729, forcingRowSums0730, forcingRowSums0731, forcingRowSums0732,
  forcingRowSums0733, forcingRowSums0734, forcingRowSums0735, forcingRowSums0736]

/-- The rows `728` to `735` pass the kernel check with their stored values. -/
theorem forcingRows_check091 : ∀ r < 8,
    forcingRowCheckAt (728 + r + 1) (forcingRowSumsList091.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0729_check
  · exact forcingRowSums0730_check
  · exact forcingRowSums0731_check
  · exact forcingRowSums0732_check
  · exact forcingRowSums0733_check
  · exact forcingRowSums0734_check
  · exact forcingRowSums0735_check
  · exact forcingRowSums0736_check

end NavierStokes.Nonuniqueness.Exact.November
