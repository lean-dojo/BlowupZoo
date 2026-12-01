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
# The rows `456` to `463` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `456` to `463` add to it?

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

* `forcingRowSums0457` to `forcingRowSums0464`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0457_check` to `forcingRowSums0464_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList057`, `forcingRows_check057`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `457`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0457 : ℕ :=
  computed_nat% (forcingRowSumsAt 457)

/-- The row of the node `457` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0457_check : forcingRowCheckAt 457 forcingRowSums0457 = true := by
  cega

/-- The stored value of the row of the node `458`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0458 : ℕ :=
  computed_nat% (forcingRowSumsAt 458)

/-- The row of the node `458` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0458_check : forcingRowCheckAt 458 forcingRowSums0458 = true := by
  cega

/-- The stored value of the row of the node `459`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0459 : ℕ :=
  computed_nat% (forcingRowSumsAt 459)

/-- The row of the node `459` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0459_check : forcingRowCheckAt 459 forcingRowSums0459 = true := by
  cega

/-- The stored value of the row of the node `460`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0460 : ℕ :=
  computed_nat% (forcingRowSumsAt 460)

/-- The row of the node `460` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0460_check : forcingRowCheckAt 460 forcingRowSums0460 = true := by
  cega

/-- The stored value of the row of the node `461`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0461 : ℕ :=
  computed_nat% (forcingRowSumsAt 461)

/-- The row of the node `461` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0461_check : forcingRowCheckAt 461 forcingRowSums0461 = true := by
  cega

/-- The stored value of the row of the node `462`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0462 : ℕ :=
  computed_nat% (forcingRowSumsAt 462)

/-- The row of the node `462` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0462_check : forcingRowCheckAt 462 forcingRowSums0462 = true := by
  cega

/-- The stored value of the row of the node `463`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0463 : ℕ :=
  computed_nat% (forcingRowSumsAt 463)

/-- The row of the node `463` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0463_check : forcingRowCheckAt 463 forcingRowSums0463 = true := by
  cega

/-- The stored value of the row of the node `464`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0464 : ℕ :=
  computed_nat% (forcingRowSumsAt 464)

/-- The row of the node `464` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0464_check : forcingRowCheckAt 464 forcingRowSums0464 = true := by
  cega

/-- The stored values of the rows `456` to `463`. -/
def forcingRowSumsList057 : List ℕ := [
  forcingRowSums0457, forcingRowSums0458, forcingRowSums0459, forcingRowSums0460,
  forcingRowSums0461, forcingRowSums0462, forcingRowSums0463, forcingRowSums0464]

/-- The rows `456` to `463` pass the kernel check with their stored values. -/
theorem forcingRows_check057 : ∀ r < 8,
    forcingRowCheckAt (456 + r + 1) (forcingRowSumsList057.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0457_check
  · exact forcingRowSums0458_check
  · exact forcingRowSums0459_check
  · exact forcingRowSums0460_check
  · exact forcingRowSums0461_check
  · exact forcingRowSums0462_check
  · exact forcingRowSums0463_check
  · exact forcingRowSums0464_check

end NavierStokes.Nonuniqueness.Exact.November
