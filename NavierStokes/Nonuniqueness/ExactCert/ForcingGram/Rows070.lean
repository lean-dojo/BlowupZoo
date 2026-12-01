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
# The rows `560` to `567` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `560` to `567` add to it?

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

* `forcingRowSums0561` to `forcingRowSums0568`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0561_check` to `forcingRowSums0568_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList070`, `forcingRows_check070`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `561`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0561 : ℕ :=
  computed_nat% (forcingRowSumsAt 561)

/-- The row of the node `561` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0561_check : forcingRowCheckAt 561 forcingRowSums0561 = true := by
  cega

/-- The stored value of the row of the node `562`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0562 : ℕ :=
  computed_nat% (forcingRowSumsAt 562)

/-- The row of the node `562` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0562_check : forcingRowCheckAt 562 forcingRowSums0562 = true := by
  cega

/-- The stored value of the row of the node `563`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0563 : ℕ :=
  computed_nat% (forcingRowSumsAt 563)

/-- The row of the node `563` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0563_check : forcingRowCheckAt 563 forcingRowSums0563 = true := by
  cega

/-- The stored value of the row of the node `564`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0564 : ℕ :=
  computed_nat% (forcingRowSumsAt 564)

/-- The row of the node `564` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0564_check : forcingRowCheckAt 564 forcingRowSums0564 = true := by
  cega

/-- The stored value of the row of the node `565`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0565 : ℕ :=
  computed_nat% (forcingRowSumsAt 565)

/-- The row of the node `565` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0565_check : forcingRowCheckAt 565 forcingRowSums0565 = true := by
  cega

/-- The stored value of the row of the node `566`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0566 : ℕ :=
  computed_nat% (forcingRowSumsAt 566)

/-- The row of the node `566` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0566_check : forcingRowCheckAt 566 forcingRowSums0566 = true := by
  cega

/-- The stored value of the row of the node `567`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0567 : ℕ :=
  computed_nat% (forcingRowSumsAt 567)

/-- The row of the node `567` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0567_check : forcingRowCheckAt 567 forcingRowSums0567 = true := by
  cega

/-- The stored value of the row of the node `568`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0568 : ℕ :=
  computed_nat% (forcingRowSumsAt 568)

/-- The row of the node `568` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0568_check : forcingRowCheckAt 568 forcingRowSums0568 = true := by
  cega

/-- The stored values of the rows `560` to `567`. -/
def forcingRowSumsList070 : List ℕ := [
  forcingRowSums0561, forcingRowSums0562, forcingRowSums0563, forcingRowSums0564,
  forcingRowSums0565, forcingRowSums0566, forcingRowSums0567, forcingRowSums0568]

/-- The rows `560` to `567` pass the kernel check with their stored values. -/
theorem forcingRows_check070 : ∀ r < 8,
    forcingRowCheckAt (560 + r + 1) (forcingRowSumsList070.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0561_check
  · exact forcingRowSums0562_check
  · exact forcingRowSums0563_check
  · exact forcingRowSums0564_check
  · exact forcingRowSums0565_check
  · exact forcingRowSums0566_check
  · exact forcingRowSums0567_check
  · exact forcingRowSums0568_check

end NavierStokes.Nonuniqueness.Exact.November
