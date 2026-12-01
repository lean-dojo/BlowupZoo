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
# The rows `920` to `927` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `920` to `927` add to it?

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

* `forcingRowSums0921` to `forcingRowSums0928`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0921_check` to `forcingRowSums0928_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList115`, `forcingRows_check115`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `921`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0921 : ℕ :=
  computed_nat% (forcingRowSumsAt 921)

/-- The row of the node `921` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0921_check : forcingRowCheckAt 921 forcingRowSums0921 = true := by
  cega

/-- The stored value of the row of the node `922`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0922 : ℕ :=
  computed_nat% (forcingRowSumsAt 922)

/-- The row of the node `922` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0922_check : forcingRowCheckAt 922 forcingRowSums0922 = true := by
  cega

/-- The stored value of the row of the node `923`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0923 : ℕ :=
  computed_nat% (forcingRowSumsAt 923)

/-- The row of the node `923` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0923_check : forcingRowCheckAt 923 forcingRowSums0923 = true := by
  cega

/-- The stored value of the row of the node `924`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0924 : ℕ :=
  computed_nat% (forcingRowSumsAt 924)

/-- The row of the node `924` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0924_check : forcingRowCheckAt 924 forcingRowSums0924 = true := by
  cega

/-- The stored value of the row of the node `925`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0925 : ℕ :=
  computed_nat% (forcingRowSumsAt 925)

/-- The row of the node `925` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0925_check : forcingRowCheckAt 925 forcingRowSums0925 = true := by
  cega

/-- The stored value of the row of the node `926`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0926 : ℕ :=
  computed_nat% (forcingRowSumsAt 926)

/-- The row of the node `926` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0926_check : forcingRowCheckAt 926 forcingRowSums0926 = true := by
  cega

/-- The stored value of the row of the node `927`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0927 : ℕ :=
  computed_nat% (forcingRowSumsAt 927)

/-- The row of the node `927` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0927_check : forcingRowCheckAt 927 forcingRowSums0927 = true := by
  cega

/-- The stored value of the row of the node `928`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0928 : ℕ :=
  computed_nat% (forcingRowSumsAt 928)

/-- The row of the node `928` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0928_check : forcingRowCheckAt 928 forcingRowSums0928 = true := by
  cega

/-- The stored values of the rows `920` to `927`. -/
def forcingRowSumsList115 : List ℕ := [
  forcingRowSums0921, forcingRowSums0922, forcingRowSums0923, forcingRowSums0924,
  forcingRowSums0925, forcingRowSums0926, forcingRowSums0927, forcingRowSums0928]

/-- The rows `920` to `927` pass the kernel check with their stored values. -/
theorem forcingRows_check115 : ∀ r < 8,
    forcingRowCheckAt (920 + r + 1) (forcingRowSumsList115.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0921_check
  · exact forcingRowSums0922_check
  · exact forcingRowSums0923_check
  · exact forcingRowSums0924_check
  · exact forcingRowSums0925_check
  · exact forcingRowSums0926_check
  · exact forcingRowSums0927_check
  · exact forcingRowSums0928_check

end NavierStokes.Nonuniqueness.Exact.November
