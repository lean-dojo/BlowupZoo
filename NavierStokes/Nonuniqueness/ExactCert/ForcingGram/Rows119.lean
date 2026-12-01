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
# The rows `952` to `959` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `952` to `959` add to it?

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

* `forcingRowSums0953` to `forcingRowSums0960`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0953_check` to `forcingRowSums0960_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList119`, `forcingRows_check119`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `953`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0953 : ℕ :=
  computed_nat% (forcingRowSumsAt 953)

/-- The row of the node `953` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0953_check : forcingRowCheckAt 953 forcingRowSums0953 = true := by
  cega

/-- The stored value of the row of the node `954`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0954 : ℕ :=
  computed_nat% (forcingRowSumsAt 954)

/-- The row of the node `954` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0954_check : forcingRowCheckAt 954 forcingRowSums0954 = true := by
  cega

/-- The stored value of the row of the node `955`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0955 : ℕ :=
  computed_nat% (forcingRowSumsAt 955)

/-- The row of the node `955` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0955_check : forcingRowCheckAt 955 forcingRowSums0955 = true := by
  cega

/-- The stored value of the row of the node `956`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0956 : ℕ :=
  computed_nat% (forcingRowSumsAt 956)

/-- The row of the node `956` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0956_check : forcingRowCheckAt 956 forcingRowSums0956 = true := by
  cega

/-- The stored value of the row of the node `957`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0957 : ℕ :=
  computed_nat% (forcingRowSumsAt 957)

/-- The row of the node `957` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0957_check : forcingRowCheckAt 957 forcingRowSums0957 = true := by
  cega

/-- The stored value of the row of the node `958`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0958 : ℕ :=
  computed_nat% (forcingRowSumsAt 958)

/-- The row of the node `958` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0958_check : forcingRowCheckAt 958 forcingRowSums0958 = true := by
  cega

/-- The stored value of the row of the node `959`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0959 : ℕ :=
  computed_nat% (forcingRowSumsAt 959)

/-- The row of the node `959` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0959_check : forcingRowCheckAt 959 forcingRowSums0959 = true := by
  cega

/-- The stored value of the row of the node `960`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0960 : ℕ :=
  computed_nat% (forcingRowSumsAt 960)

/-- The row of the node `960` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0960_check : forcingRowCheckAt 960 forcingRowSums0960 = true := by
  cega

/-- The stored values of the rows `952` to `959`. -/
def forcingRowSumsList119 : List ℕ := [
  forcingRowSums0953, forcingRowSums0954, forcingRowSums0955, forcingRowSums0956,
  forcingRowSums0957, forcingRowSums0958, forcingRowSums0959, forcingRowSums0960]

/-- The rows `952` to `959` pass the kernel check with their stored values. -/
theorem forcingRows_check119 : ∀ r < 8,
    forcingRowCheckAt (952 + r + 1) (forcingRowSumsList119.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0953_check
  · exact forcingRowSums0954_check
  · exact forcingRowSums0955_check
  · exact forcingRowSums0956_check
  · exact forcingRowSums0957_check
  · exact forcingRowSums0958_check
  · exact forcingRowSums0959_check
  · exact forcingRowSums0960_check

end NavierStokes.Nonuniqueness.Exact.November
