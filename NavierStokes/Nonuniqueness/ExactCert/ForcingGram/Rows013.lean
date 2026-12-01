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
# The rows `104` to `111` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `104` to `111` add to it?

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

* `forcingRowSums0105` to `forcingRowSums0112`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0105_check` to `forcingRowSums0112_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList013`, `forcingRows_check013`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `105`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0105 : ℕ :=
  computed_nat% (forcingRowSumsAt 105)

/-- The row of the node `105` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0105_check : forcingRowCheckAt 105 forcingRowSums0105 = true := by
  cega

/-- The stored value of the row of the node `106`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0106 : ℕ :=
  computed_nat% (forcingRowSumsAt 106)

/-- The row of the node `106` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0106_check : forcingRowCheckAt 106 forcingRowSums0106 = true := by
  cega

/-- The stored value of the row of the node `107`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0107 : ℕ :=
  computed_nat% (forcingRowSumsAt 107)

/-- The row of the node `107` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0107_check : forcingRowCheckAt 107 forcingRowSums0107 = true := by
  cega

/-- The stored value of the row of the node `108`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0108 : ℕ :=
  computed_nat% (forcingRowSumsAt 108)

/-- The row of the node `108` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0108_check : forcingRowCheckAt 108 forcingRowSums0108 = true := by
  cega

/-- The stored value of the row of the node `109`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0109 : ℕ :=
  computed_nat% (forcingRowSumsAt 109)

/-- The row of the node `109` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0109_check : forcingRowCheckAt 109 forcingRowSums0109 = true := by
  cega

/-- The stored value of the row of the node `110`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0110 : ℕ :=
  computed_nat% (forcingRowSumsAt 110)

/-- The row of the node `110` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0110_check : forcingRowCheckAt 110 forcingRowSums0110 = true := by
  cega

/-- The stored value of the row of the node `111`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0111 : ℕ :=
  computed_nat% (forcingRowSumsAt 111)

/-- The row of the node `111` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0111_check : forcingRowCheckAt 111 forcingRowSums0111 = true := by
  cega

/-- The stored value of the row of the node `112`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0112 : ℕ :=
  computed_nat% (forcingRowSumsAt 112)

/-- The row of the node `112` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0112_check : forcingRowCheckAt 112 forcingRowSums0112 = true := by
  cega

/-- The stored values of the rows `104` to `111`. -/
def forcingRowSumsList013 : List ℕ := [
  forcingRowSums0105, forcingRowSums0106, forcingRowSums0107, forcingRowSums0108,
  forcingRowSums0109, forcingRowSums0110, forcingRowSums0111, forcingRowSums0112]

/-- The rows `104` to `111` pass the kernel check with their stored values. -/
theorem forcingRows_check013 : ∀ r < 8,
    forcingRowCheckAt (104 + r + 1) (forcingRowSumsList013.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0105_check
  · exact forcingRowSums0106_check
  · exact forcingRowSums0107_check
  · exact forcingRowSums0108_check
  · exact forcingRowSums0109_check
  · exact forcingRowSums0110_check
  · exact forcingRowSums0111_check
  · exact forcingRowSums0112_check

end NavierStokes.Nonuniqueness.Exact.November
