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
# The rows `360` to `367` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `360` to `367` add to it?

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

* `forcingRowSums0361` to `forcingRowSums0368`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0361_check` to `forcingRowSums0368_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList045`, `forcingRows_check045`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `361`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0361 : ℕ :=
  computed_nat% (forcingRowSumsAt 361)

/-- The row of the node `361` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0361_check : forcingRowCheckAt 361 forcingRowSums0361 = true := by
  cega

/-- The stored value of the row of the node `362`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0362 : ℕ :=
  computed_nat% (forcingRowSumsAt 362)

/-- The row of the node `362` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0362_check : forcingRowCheckAt 362 forcingRowSums0362 = true := by
  cega

/-- The stored value of the row of the node `363`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0363 : ℕ :=
  computed_nat% (forcingRowSumsAt 363)

/-- The row of the node `363` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0363_check : forcingRowCheckAt 363 forcingRowSums0363 = true := by
  cega

/-- The stored value of the row of the node `364`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0364 : ℕ :=
  computed_nat% (forcingRowSumsAt 364)

/-- The row of the node `364` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0364_check : forcingRowCheckAt 364 forcingRowSums0364 = true := by
  cega

/-- The stored value of the row of the node `365`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0365 : ℕ :=
  computed_nat% (forcingRowSumsAt 365)

/-- The row of the node `365` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0365_check : forcingRowCheckAt 365 forcingRowSums0365 = true := by
  cega

/-- The stored value of the row of the node `366`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0366 : ℕ :=
  computed_nat% (forcingRowSumsAt 366)

/-- The row of the node `366` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0366_check : forcingRowCheckAt 366 forcingRowSums0366 = true := by
  cega

/-- The stored value of the row of the node `367`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0367 : ℕ :=
  computed_nat% (forcingRowSumsAt 367)

/-- The row of the node `367` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0367_check : forcingRowCheckAt 367 forcingRowSums0367 = true := by
  cega

/-- The stored value of the row of the node `368`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0368 : ℕ :=
  computed_nat% (forcingRowSumsAt 368)

/-- The row of the node `368` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0368_check : forcingRowCheckAt 368 forcingRowSums0368 = true := by
  cega

/-- The stored values of the rows `360` to `367`. -/
def forcingRowSumsList045 : List ℕ := [
  forcingRowSums0361, forcingRowSums0362, forcingRowSums0363, forcingRowSums0364,
  forcingRowSums0365, forcingRowSums0366, forcingRowSums0367, forcingRowSums0368]

/-- The rows `360` to `367` pass the kernel check with their stored values. -/
theorem forcingRows_check045 : ∀ r < 8,
    forcingRowCheckAt (360 + r + 1) (forcingRowSumsList045.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0361_check
  · exact forcingRowSums0362_check
  · exact forcingRowSums0363_check
  · exact forcingRowSums0364_check
  · exact forcingRowSums0365_check
  · exact forcingRowSums0366_check
  · exact forcingRowSums0367_check
  · exact forcingRowSums0368_check

end NavierStokes.Nonuniqueness.Exact.November
