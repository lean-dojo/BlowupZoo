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
# The rows `928` to `935` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `928` to `935` add to it?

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

* `forcingRowSums0929` to `forcingRowSums0936`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0929_check` to `forcingRowSums0936_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList116`, `forcingRows_check116`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `929`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0929 : ℕ :=
  computed_nat% (forcingRowSumsAt 929)

/-- The row of the node `929` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0929_check : forcingRowCheckAt 929 forcingRowSums0929 = true := by
  cega

/-- The stored value of the row of the node `930`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0930 : ℕ :=
  computed_nat% (forcingRowSumsAt 930)

/-- The row of the node `930` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0930_check : forcingRowCheckAt 930 forcingRowSums0930 = true := by
  cega

/-- The stored value of the row of the node `931`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0931 : ℕ :=
  computed_nat% (forcingRowSumsAt 931)

/-- The row of the node `931` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0931_check : forcingRowCheckAt 931 forcingRowSums0931 = true := by
  cega

/-- The stored value of the row of the node `932`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0932 : ℕ :=
  computed_nat% (forcingRowSumsAt 932)

/-- The row of the node `932` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0932_check : forcingRowCheckAt 932 forcingRowSums0932 = true := by
  cega

/-- The stored value of the row of the node `933`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0933 : ℕ :=
  computed_nat% (forcingRowSumsAt 933)

/-- The row of the node `933` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0933_check : forcingRowCheckAt 933 forcingRowSums0933 = true := by
  cega

/-- The stored value of the row of the node `934`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0934 : ℕ :=
  computed_nat% (forcingRowSumsAt 934)

/-- The row of the node `934` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0934_check : forcingRowCheckAt 934 forcingRowSums0934 = true := by
  cega

/-- The stored value of the row of the node `935`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0935 : ℕ :=
  computed_nat% (forcingRowSumsAt 935)

/-- The row of the node `935` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0935_check : forcingRowCheckAt 935 forcingRowSums0935 = true := by
  cega

/-- The stored value of the row of the node `936`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0936 : ℕ :=
  computed_nat% (forcingRowSumsAt 936)

/-- The row of the node `936` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0936_check : forcingRowCheckAt 936 forcingRowSums0936 = true := by
  cega

/-- The stored values of the rows `928` to `935`. -/
def forcingRowSumsList116 : List ℕ := [
  forcingRowSums0929, forcingRowSums0930, forcingRowSums0931, forcingRowSums0932,
  forcingRowSums0933, forcingRowSums0934, forcingRowSums0935, forcingRowSums0936]

/-- The rows `928` to `935` pass the kernel check with their stored values. -/
theorem forcingRows_check116 : ∀ r < 8,
    forcingRowCheckAt (928 + r + 1) (forcingRowSumsList116.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0929_check
  · exact forcingRowSums0930_check
  · exact forcingRowSums0931_check
  · exact forcingRowSums0932_check
  · exact forcingRowSums0933_check
  · exact forcingRowSums0934_check
  · exact forcingRowSums0935_check
  · exact forcingRowSums0936_check

end NavierStokes.Nonuniqueness.Exact.November
