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
# The rows `1016` to `1023` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1016` to `1023` add to it?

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

* `forcingRowSums1017` to `forcingRowSums1024`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1017_check` to `forcingRowSums1024_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList127`, `forcingRows_check127`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1017`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1017 : ℕ :=
  computed_nat% (forcingRowSumsAt 1017)

/-- The row of the node `1017` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1017_check : forcingRowCheckAt 1017 forcingRowSums1017 = true := by
  cega

/-- The stored value of the row of the node `1018`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1018 : ℕ :=
  computed_nat% (forcingRowSumsAt 1018)

/-- The row of the node `1018` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1018_check : forcingRowCheckAt 1018 forcingRowSums1018 = true := by
  cega

/-- The stored value of the row of the node `1019`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1019 : ℕ :=
  computed_nat% (forcingRowSumsAt 1019)

/-- The row of the node `1019` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1019_check : forcingRowCheckAt 1019 forcingRowSums1019 = true := by
  cega

/-- The stored value of the row of the node `1020`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1020 : ℕ :=
  computed_nat% (forcingRowSumsAt 1020)

/-- The row of the node `1020` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1020_check : forcingRowCheckAt 1020 forcingRowSums1020 = true := by
  cega

/-- The stored value of the row of the node `1021`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1021 : ℕ :=
  computed_nat% (forcingRowSumsAt 1021)

/-- The row of the node `1021` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1021_check : forcingRowCheckAt 1021 forcingRowSums1021 = true := by
  cega

/-- The stored value of the row of the node `1022`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1022 : ℕ :=
  computed_nat% (forcingRowSumsAt 1022)

/-- The row of the node `1022` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1022_check : forcingRowCheckAt 1022 forcingRowSums1022 = true := by
  cega

/-- The stored value of the row of the node `1023`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1023 : ℕ :=
  computed_nat% (forcingRowSumsAt 1023)

/-- The row of the node `1023` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1023_check : forcingRowCheckAt 1023 forcingRowSums1023 = true := by
  cega

/-- The stored value of the row of the node `1024`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1024 : ℕ :=
  computed_nat% (forcingRowSumsAt 1024)

/-- The row of the node `1024` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1024_check : forcingRowCheckAt 1024 forcingRowSums1024 = true := by
  cega

/-- The stored values of the rows `1016` to `1023`. -/
def forcingRowSumsList127 : List ℕ := [
  forcingRowSums1017, forcingRowSums1018, forcingRowSums1019, forcingRowSums1020,
  forcingRowSums1021, forcingRowSums1022, forcingRowSums1023, forcingRowSums1024]

/-- The rows `1016` to `1023` pass the kernel check with their stored values. -/
theorem forcingRows_check127 : ∀ r < 8,
    forcingRowCheckAt (1016 + r + 1) (forcingRowSumsList127.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1017_check
  · exact forcingRowSums1018_check
  · exact forcingRowSums1019_check
  · exact forcingRowSums1020_check
  · exact forcingRowSums1021_check
  · exact forcingRowSums1022_check
  · exact forcingRowSums1023_check
  · exact forcingRowSums1024_check

end NavierStokes.Nonuniqueness.Exact.November
