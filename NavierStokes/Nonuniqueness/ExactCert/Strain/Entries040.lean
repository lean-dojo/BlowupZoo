/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests031

/-!
# The rows 320 to 327 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `320` to `327` of the mesh `β_j = j π / 2820`?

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

* `entries0320` to `entries0327` (one example, the November profile): the stored
  numbers.
* `entries0320_eq` to `entries0327_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `320` of the mesh, as the kernel computes them. -/
noncomputable def entries0320 : ℕ := kernel_nat% (rowPack 320)

/-- The stored number is `rowPack 320`. -/
theorem entries0320_eq : rowPack 320 = entries0320 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `321` of the mesh, as the kernel computes them. -/
noncomputable def entries0321 : ℕ := kernel_nat% (rowPack 321)

/-- The stored number is `rowPack 321`. -/
theorem entries0321_eq : rowPack 321 = entries0321 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `322` of the mesh, as the kernel computes them. -/
noncomputable def entries0322 : ℕ := kernel_nat% (rowPack 322)

/-- The stored number is `rowPack 322`. -/
theorem entries0322_eq : rowPack 322 = entries0322 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `323` of the mesh, as the kernel computes them. -/
noncomputable def entries0323 : ℕ := kernel_nat% (rowPack 323)

/-- The stored number is `rowPack 323`. -/
theorem entries0323_eq : rowPack 323 = entries0323 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `324` of the mesh, as the kernel computes them. -/
noncomputable def entries0324 : ℕ := kernel_nat% (rowPack 324)

/-- The stored number is `rowPack 324`. -/
theorem entries0324_eq : rowPack 324 = entries0324 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `325` of the mesh, as the kernel computes them. -/
noncomputable def entries0325 : ℕ := kernel_nat% (rowPack 325)

/-- The stored number is `rowPack 325`. -/
theorem entries0325_eq : rowPack 325 = entries0325 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `326` of the mesh, as the kernel computes them. -/
noncomputable def entries0326 : ℕ := kernel_nat% (rowPack 326)

/-- The stored number is `rowPack 326`. -/
theorem entries0326_eq : rowPack 326 = entries0326 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `327` of the mesh, as the kernel computes them. -/
noncomputable def entries0327 : ℕ := kernel_nat% (rowPack 327)

/-- The stored number is `rowPack 327`. -/
theorem entries0327_eq : rowPack 327 = entries0327 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
