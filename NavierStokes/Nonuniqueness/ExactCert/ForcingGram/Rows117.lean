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
# The rows `936` to `943` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `936` to `943` add to it?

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

* `forcingRowSums0937` to `forcingRowSums0944`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0937_check` to `forcingRowSums0944_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList117`, `forcingRows_check117`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `937`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0937 : ℕ :=
  computed_nat% (forcingRowSumsAt 937)

/-- The row of the node `937` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0937_check : forcingRowCheckAt 937 forcingRowSums0937 = true := by
  cega

/-- The stored value of the row of the node `938`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0938 : ℕ :=
  computed_nat% (forcingRowSumsAt 938)

/-- The row of the node `938` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0938_check : forcingRowCheckAt 938 forcingRowSums0938 = true := by
  cega

/-- The stored value of the row of the node `939`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0939 : ℕ :=
  computed_nat% (forcingRowSumsAt 939)

/-- The row of the node `939` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0939_check : forcingRowCheckAt 939 forcingRowSums0939 = true := by
  cega

/-- The stored value of the row of the node `940`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0940 : ℕ :=
  computed_nat% (forcingRowSumsAt 940)

/-- The row of the node `940` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0940_check : forcingRowCheckAt 940 forcingRowSums0940 = true := by
  cega

/-- The stored value of the row of the node `941`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0941 : ℕ :=
  computed_nat% (forcingRowSumsAt 941)

/-- The row of the node `941` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0941_check : forcingRowCheckAt 941 forcingRowSums0941 = true := by
  cega

/-- The stored value of the row of the node `942`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0942 : ℕ :=
  computed_nat% (forcingRowSumsAt 942)

/-- The row of the node `942` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0942_check : forcingRowCheckAt 942 forcingRowSums0942 = true := by
  cega

/-- The stored value of the row of the node `943`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0943 : ℕ :=
  computed_nat% (forcingRowSumsAt 943)

/-- The row of the node `943` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0943_check : forcingRowCheckAt 943 forcingRowSums0943 = true := by
  cega

/-- The stored value of the row of the node `944`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0944 : ℕ :=
  computed_nat% (forcingRowSumsAt 944)

/-- The row of the node `944` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0944_check : forcingRowCheckAt 944 forcingRowSums0944 = true := by
  cega

/-- The stored values of the rows `936` to `943`. -/
def forcingRowSumsList117 : List ℕ := [
  forcingRowSums0937, forcingRowSums0938, forcingRowSums0939, forcingRowSums0940,
  forcingRowSums0941, forcingRowSums0942, forcingRowSums0943, forcingRowSums0944]

/-- The rows `936` to `943` pass the kernel check with their stored values. -/
theorem forcingRows_check117 : ∀ r < 8,
    forcingRowCheckAt (936 + r + 1) (forcingRowSumsList117.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0937_check
  · exact forcingRowSums0938_check
  · exact forcingRowSums0939_check
  · exact forcingRowSums0940_check
  · exact forcingRowSums0941_check
  · exact forcingRowSums0942_check
  · exact forcingRowSums0943_check
  · exact forcingRowSums0944_check

end NavierStokes.Nonuniqueness.Exact.November
