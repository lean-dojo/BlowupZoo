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
# The rows `960` to `967` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `960` to `967` add to it?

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

* `forcingRowSums0961` to `forcingRowSums0968`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0961_check` to `forcingRowSums0968_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList120`, `forcingRows_check120`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `961`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0961 : ℕ :=
  computed_nat% (forcingRowSumsAt 961)

/-- The row of the node `961` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0961_check : forcingRowCheckAt 961 forcingRowSums0961 = true := by
  cega

/-- The stored value of the row of the node `962`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0962 : ℕ :=
  computed_nat% (forcingRowSumsAt 962)

/-- The row of the node `962` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0962_check : forcingRowCheckAt 962 forcingRowSums0962 = true := by
  cega

/-- The stored value of the row of the node `963`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0963 : ℕ :=
  computed_nat% (forcingRowSumsAt 963)

/-- The row of the node `963` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0963_check : forcingRowCheckAt 963 forcingRowSums0963 = true := by
  cega

/-- The stored value of the row of the node `964`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0964 : ℕ :=
  computed_nat% (forcingRowSumsAt 964)

/-- The row of the node `964` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0964_check : forcingRowCheckAt 964 forcingRowSums0964 = true := by
  cega

/-- The stored value of the row of the node `965`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0965 : ℕ :=
  computed_nat% (forcingRowSumsAt 965)

/-- The row of the node `965` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0965_check : forcingRowCheckAt 965 forcingRowSums0965 = true := by
  cega

/-- The stored value of the row of the node `966`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0966 : ℕ :=
  computed_nat% (forcingRowSumsAt 966)

/-- The row of the node `966` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0966_check : forcingRowCheckAt 966 forcingRowSums0966 = true := by
  cega

/-- The stored value of the row of the node `967`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0967 : ℕ :=
  computed_nat% (forcingRowSumsAt 967)

/-- The row of the node `967` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0967_check : forcingRowCheckAt 967 forcingRowSums0967 = true := by
  cega

/-- The stored value of the row of the node `968`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0968 : ℕ :=
  computed_nat% (forcingRowSumsAt 968)

/-- The row of the node `968` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0968_check : forcingRowCheckAt 968 forcingRowSums0968 = true := by
  cega

/-- The stored values of the rows `960` to `967`. -/
def forcingRowSumsList120 : List ℕ := [
  forcingRowSums0961, forcingRowSums0962, forcingRowSums0963, forcingRowSums0964,
  forcingRowSums0965, forcingRowSums0966, forcingRowSums0967, forcingRowSums0968]

/-- The rows `960` to `967` pass the kernel check with their stored values. -/
theorem forcingRows_check120 : ∀ r < 8,
    forcingRowCheckAt (960 + r + 1) (forcingRowSumsList120.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0961_check
  · exact forcingRowSums0962_check
  · exact forcingRowSums0963_check
  · exact forcingRowSums0964_check
  · exact forcingRowSums0965_check
  · exact forcingRowSums0966_check
  · exact forcingRowSums0967_check
  · exact forcingRowSums0968_check

end NavierStokes.Nonuniqueness.Exact.November
