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
# The rows `888` to `895` of the Gram matrix of the fields `F_j^U`

## Motivation

The matrix above the Gram matrix of the fields `F_j^U` of (4.83) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) is a sum over the rows `β_j = (j + 1) π / 2424`, `j < 1211`, of the
period rule in orbit form. What do the rows `888` to `895` add to it?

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

* `forcingRowSums0889` to `forcingRowSums0896`: the stored values of the rows, `325`
  signed slots of width `128` each (the number in the name is the node `j + 1`).
* `forcingRowSums0889_check` to `forcingRowSums0896_check`: the rows pass
  `forcingRowCheckAt`.
* `forcingRowSumsList111`, `forcingRows_check111`: the same as a list and one statement for the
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

/-- The stored value of the row of the node `889`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0889 : ℕ :=
  computed_nat% (forcingRowSumsAt 889)

/-- The row of the node `889` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0889_check : forcingRowCheckAt 889 forcingRowSums0889 = true := by
  cega

/-- The stored value of the row of the node `890`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0890 : ℕ :=
  computed_nat% (forcingRowSumsAt 890)

/-- The row of the node `890` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0890_check : forcingRowCheckAt 890 forcingRowSums0890 = true := by
  cega

/-- The stored value of the row of the node `891`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0891 : ℕ :=
  computed_nat% (forcingRowSumsAt 891)

/-- The row of the node `891` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0891_check : forcingRowCheckAt 891 forcingRowSums0891 = true := by
  cega

/-- The stored value of the row of the node `892`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0892 : ℕ :=
  computed_nat% (forcingRowSumsAt 892)

/-- The row of the node `892` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0892_check : forcingRowCheckAt 892 forcingRowSums0892 = true := by
  cega

/-- The stored value of the row of the node `893`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0893 : ℕ :=
  computed_nat% (forcingRowSumsAt 893)

/-- The row of the node `893` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0893_check : forcingRowCheckAt 893 forcingRowSums0893 = true := by
  cega

/-- The stored value of the row of the node `894`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0894 : ℕ :=
  computed_nat% (forcingRowSumsAt 894)

/-- The row of the node `894` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0894_check : forcingRowCheckAt 894 forcingRowSums0894 = true := by
  cega

/-- The stored value of the row of the node `895`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0895 : ℕ :=
  computed_nat% (forcingRowSumsAt 895)

/-- The row of the node `895` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0895_check : forcingRowCheckAt 895 forcingRowSums0895 = true := by
  cega

/-- The stored value of the row of the node `896`: the entries of the matrix of the 18 forcing
fields against the raw eigenfunction over `2⁵⁶`, rounded, in signed slots of width `128`, slot
`18 i + j`, and in the slot `324` the trace of the matrix against column `0` alone. Computed
during elaboration. -/
def forcingRowSums0896 : ℕ :=
  computed_nat% (forcingRowSumsAt 896)

/-- The row of the node `896` passes the kernel check with its stored value. The kernel
evaluates the matrix of the row. -/
theorem forcingRowSums0896_check : forcingRowCheckAt 896 forcingRowSums0896 = true := by
  cega

/-- The stored values of the rows `888` to `895`. -/
def forcingRowSumsList111 : List ℕ := [
  forcingRowSums0889, forcingRowSums0890, forcingRowSums0891, forcingRowSums0892,
  forcingRowSums0893, forcingRowSums0894, forcingRowSums0895, forcingRowSums0896]

/-- The rows `888` to `895` pass the kernel check with their stored values. -/
theorem forcingRows_check111 : ∀ r < 8,
    forcingRowCheckAt (888 + r + 1) (forcingRowSumsList111.getD r 0) = true := by
  intro r hr
  interval_cases r
  · exact forcingRowSums0889_check
  · exact forcingRowSums0890_check
  · exact forcingRowSums0891_check
  · exact forcingRowSums0892_check
  · exact forcingRowSums0893_check
  · exact forcingRowSums0894_check
  · exact forcingRowSums0895_check
  · exact forcingRowSums0896_check

end NavierStokes.Nonuniqueness.Exact.November
