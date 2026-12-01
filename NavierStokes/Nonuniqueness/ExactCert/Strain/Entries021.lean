/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests012

/-!
# The rows 168 to 175 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `168` to `175` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next. The module imports the `Entries` module 8 places before it and the `Tests`
module 9 places before it only to be built after them: the modules form 8 chains, so a build runs at
most 8 kernel checks of rows at a time, and it tests a block of rows before it stores the next block
of its chain.

## Main results

* `entries0168` to `entries0175` (one example, the November profile): the stored
  numbers.
* `entries0168_eq` to `entries0175_eq` (one example): each stored number is
  `rowPack j`.

## Relations

`rowPack` is defined in `Strain/Nodes.lean` and `kernel_nat%` in
`Upstream/SymLean/Numerics/KernelLiteral.lean`. The `Tests` modules read the stored numbers.

## What stays open

Nothing beyond the comparison.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases the numbers of a
-- row before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open CAS.Numerics

/-- The six rows of entries of the row `168` of the mesh, as the kernel computes them. -/
noncomputable def entries0168 : ℕ := kernel_nat% (rowPack 168)

/-- The stored number is `rowPack 168`. -/
theorem entries0168_eq : rowPack 168 = entries0168 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `169` of the mesh, as the kernel computes them. -/
noncomputable def entries0169 : ℕ := kernel_nat% (rowPack 169)

/-- The stored number is `rowPack 169`. -/
theorem entries0169_eq : rowPack 169 = entries0169 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `170` of the mesh, as the kernel computes them. -/
noncomputable def entries0170 : ℕ := kernel_nat% (rowPack 170)

/-- The stored number is `rowPack 170`. -/
theorem entries0170_eq : rowPack 170 = entries0170 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `171` of the mesh, as the kernel computes them. -/
noncomputable def entries0171 : ℕ := kernel_nat% (rowPack 171)

/-- The stored number is `rowPack 171`. -/
theorem entries0171_eq : rowPack 171 = entries0171 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `172` of the mesh, as the kernel computes them. -/
noncomputable def entries0172 : ℕ := kernel_nat% (rowPack 172)

/-- The stored number is `rowPack 172`. -/
theorem entries0172_eq : rowPack 172 = entries0172 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `173` of the mesh, as the kernel computes them. -/
noncomputable def entries0173 : ℕ := kernel_nat% (rowPack 173)

/-- The stored number is `rowPack 173`. -/
theorem entries0173_eq : rowPack 173 = entries0173 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `174` of the mesh, as the kernel computes them. -/
noncomputable def entries0174 : ℕ := kernel_nat% (rowPack 174)

/-- The stored number is `rowPack 174`. -/
theorem entries0174_eq : rowPack 174 = entries0174 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `175` of the mesh, as the kernel computes them. -/
noncomputable def entries0175 : ℕ := kernel_nat% (rowPack 175)

/-- The stored number is `rowPack 175`. -/
theorem entries0175_eq : rowPack 175 = entries0175 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
