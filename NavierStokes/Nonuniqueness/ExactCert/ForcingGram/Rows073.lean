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
# The rows `584` to `591` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `584` to `591` add to it?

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

* `forcingRowSums0585` to `forcingRowSums0592`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0585_check` to `forcingRowSums0592_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList073`, `forcingRows_check073`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `585`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0585 : ℕ :=
  computed_nat% (forcingRowSumsAt 585)

/-- The row of the node `585` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0585_check : forcingRowCheckAt 585 forcingRowSums0585 = true := by
  cega

/-- The stored value of the row of the node `586`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0586 : ℕ :=
  computed_nat% (forcingRowSumsAt 586)

/-- The row of the node `586` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0586_check : forcingRowCheckAt 586 forcingRowSums0586 = true := by
  cega

/-- The stored value of the row of the node `587`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0587 : ℕ :=
  computed_nat% (forcingRowSumsAt 587)

/-- The row of the node `587` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0587_check : forcingRowCheckAt 587 forcingRowSums0587 = true := by
  cega

/-- The stored value of the row of the node `588`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0588 : ℕ :=
  computed_nat% (forcingRowSumsAt 588)

/-- The row of the node `588` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0588_check : forcingRowCheckAt 588 forcingRowSums0588 = true := by
  cega

/-- The stored value of the row of the node `589`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0589 : ℕ :=
  computed_nat% (forcingRowSumsAt 589)

/-- The row of the node `589` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0589_check : forcingRowCheckAt 589 forcingRowSums0589 = true := by
  cega

/-- The stored value of the row of the node `590`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0590 : ℕ :=
  computed_nat% (forcingRowSumsAt 590)

/-- The row of the node `590` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0590_check : forcingRowCheckAt 590 forcingRowSums0590 = true := by
  cega

/-- The stored value of the row of the node `591`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0591 : ℕ :=
  computed_nat% (forcingRowSumsAt 591)

/-- The row of the node `591` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0591_check : forcingRowCheckAt 591 forcingRowSums0591 = true := by
  cega

/-- The stored value of the row of the node `592`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0592 : ℕ :=
  computed_nat% (forcingRowSumsAt 592)

/-- The row of the node `592` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0592_check : forcingRowCheckAt 592 forcingRowSums0592 = true := by
  cega

/-- The stored values of the rows `584` to `591`. -/
def forcingRowSumsList073 : List ℕ := [
  forcingRowSums0585, forcingRowSums0586, forcingRowSums0587, forcingRowSums0588,
  forcingRowSums0589, forcingRowSums0590, forcingRowSums0591, forcingRowSums0592]

/-- The rows `584` to `591` pass the kernel check with their stored values. -/
theorem forcingRows_check073 : ∀ r < 8,
    forcingRowCheckAt (584 + r + 1) (forcingRowSumsList073.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0585_check
  · exact forcingRowSums0586_check
  · exact forcingRowSums0587_check
  · exact forcingRowSums0588_check
  · exact forcingRowSums0589_check
  · exact forcingRowSums0590_check
  · exact forcingRowSums0591_check
  · exact forcingRowSums0592_check

end NavierStokes.Nonuniqueness.Exact.November
