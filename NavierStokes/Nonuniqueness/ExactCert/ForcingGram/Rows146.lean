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
# The rows `1168` to `1175` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `1168` to `1175` add to it?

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

* `forcingRowSums1169` to `forcingRowSums1176`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums1169_check` to `forcingRowSums1176_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList146`, `forcingRows_check146`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `1169`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1169 : ℕ :=
  computed_nat% (forcingRowSumsAt 1169)

/-- The row of the node `1169` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1169_check : forcingRowCheckAt 1169 forcingRowSums1169 = true := by
  cega

/-- The stored value of the row of the node `1170`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1170 : ℕ :=
  computed_nat% (forcingRowSumsAt 1170)

/-- The row of the node `1170` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1170_check : forcingRowCheckAt 1170 forcingRowSums1170 = true := by
  cega

/-- The stored value of the row of the node `1171`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1171 : ℕ :=
  computed_nat% (forcingRowSumsAt 1171)

/-- The row of the node `1171` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1171_check : forcingRowCheckAt 1171 forcingRowSums1171 = true := by
  cega

/-- The stored value of the row of the node `1172`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1172 : ℕ :=
  computed_nat% (forcingRowSumsAt 1172)

/-- The row of the node `1172` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1172_check : forcingRowCheckAt 1172 forcingRowSums1172 = true := by
  cega

/-- The stored value of the row of the node `1173`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1173 : ℕ :=
  computed_nat% (forcingRowSumsAt 1173)

/-- The row of the node `1173` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1173_check : forcingRowCheckAt 1173 forcingRowSums1173 = true := by
  cega

/-- The stored value of the row of the node `1174`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1174 : ℕ :=
  computed_nat% (forcingRowSumsAt 1174)

/-- The row of the node `1174` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1174_check : forcingRowCheckAt 1174 forcingRowSums1174 = true := by
  cega

/-- The stored value of the row of the node `1175`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1175 : ℕ :=
  computed_nat% (forcingRowSumsAt 1175)

/-- The row of the node `1175` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1175_check : forcingRowCheckAt 1175 forcingRowSums1175 = true := by
  cega

/-- The stored value of the row of the node `1176`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums1176 : ℕ :=
  computed_nat% (forcingRowSumsAt 1176)

/-- The row of the node `1176` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums1176_check : forcingRowCheckAt 1176 forcingRowSums1176 = true := by
  cega

/-- The stored values of the rows `1168` to `1175`. -/
def forcingRowSumsList146 : List ℕ := [
  forcingRowSums1169, forcingRowSums1170, forcingRowSums1171, forcingRowSums1172,
  forcingRowSums1173, forcingRowSums1174, forcingRowSums1175, forcingRowSums1176]

/-- The rows `1168` to `1175` pass the kernel check with their stored values. -/
theorem forcingRows_check146 : ∀ r < 8,
    forcingRowCheckAt (1168 + r + 1) (forcingRowSumsList146.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums1169_check
  · exact forcingRowSums1170_check
  · exact forcingRowSums1171_check
  · exact forcingRowSums1172_check
  · exact forcingRowSums1173_check
  · exact forcingRowSums1174_check
  · exact forcingRowSums1175_check
  · exact forcingRowSums1176_check

end NavierStokes.Nonuniqueness.Exact.November
