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
# The rows `880` to `887` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `880` to `887` add to it?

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

* `forcingRowSums0881` to `forcingRowSums0888`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0881_check` to `forcingRowSums0888_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList110`, `forcingRows_check110`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `881`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0881 : ℕ :=
  computed_nat% (forcingRowSumsAt 881)

/-- The row of the node `881` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0881_check : forcingRowCheckAt 881 forcingRowSums0881 = true := by
  cega

/-- The stored value of the row of the node `882`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0882 : ℕ :=
  computed_nat% (forcingRowSumsAt 882)

/-- The row of the node `882` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0882_check : forcingRowCheckAt 882 forcingRowSums0882 = true := by
  cega

/-- The stored value of the row of the node `883`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0883 : ℕ :=
  computed_nat% (forcingRowSumsAt 883)

/-- The row of the node `883` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0883_check : forcingRowCheckAt 883 forcingRowSums0883 = true := by
  cega

/-- The stored value of the row of the node `884`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0884 : ℕ :=
  computed_nat% (forcingRowSumsAt 884)

/-- The row of the node `884` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0884_check : forcingRowCheckAt 884 forcingRowSums0884 = true := by
  cega

/-- The stored value of the row of the node `885`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0885 : ℕ :=
  computed_nat% (forcingRowSumsAt 885)

/-- The row of the node `885` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0885_check : forcingRowCheckAt 885 forcingRowSums0885 = true := by
  cega

/-- The stored value of the row of the node `886`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0886 : ℕ :=
  computed_nat% (forcingRowSumsAt 886)

/-- The row of the node `886` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0886_check : forcingRowCheckAt 886 forcingRowSums0886 = true := by
  cega

/-- The stored value of the row of the node `887`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0887 : ℕ :=
  computed_nat% (forcingRowSumsAt 887)

/-- The row of the node `887` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0887_check : forcingRowCheckAt 887 forcingRowSums0887 = true := by
  cega

/-- The stored value of the row of the node `888`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0888 : ℕ :=
  computed_nat% (forcingRowSumsAt 888)

/-- The row of the node `888` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0888_check : forcingRowCheckAt 888 forcingRowSums0888 = true := by
  cega

/-- The stored values of the rows `880` to `887`. -/
def forcingRowSumsList110 : List ℕ := [
  forcingRowSums0881, forcingRowSums0882, forcingRowSums0883, forcingRowSums0884,
  forcingRowSums0885, forcingRowSums0886, forcingRowSums0887, forcingRowSums0888]

/-- The rows `880` to `887` pass the kernel check with their stored values. -/
theorem forcingRows_check110 : ∀ r < 8,
    forcingRowCheckAt (880 + r + 1) (forcingRowSumsList110.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0881_check
  · exact forcingRowSums0882_check
  · exact forcingRowSums0883_check
  · exact forcingRowSums0884_check
  · exact forcingRowSums0885_check
  · exact forcingRowSums0886_check
  · exact forcingRowSums0887_check
  · exact forcingRowSums0888_check

end NavierStokes.Nonuniqueness.Exact.November
