/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests051

/-!
# The rows 480 to 487 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `480` to `487` of the mesh `β_j = j π / 2820`?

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

* `entries0480` to `entries0487` (one example, the November profile): the stored
  numbers.
* `entries0480_eq` to `entries0487_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `480` of the mesh, as the kernel computes them. -/
noncomputable def entries0480 : ℕ := kernel_nat% (rowPack 480)

/-- The stored number is `rowPack 480`. -/
theorem entries0480_eq : rowPack 480 = entries0480 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `481` of the mesh, as the kernel computes them. -/
noncomputable def entries0481 : ℕ := kernel_nat% (rowPack 481)

/-- The stored number is `rowPack 481`. -/
theorem entries0481_eq : rowPack 481 = entries0481 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `482` of the mesh, as the kernel computes them. -/
noncomputable def entries0482 : ℕ := kernel_nat% (rowPack 482)

/-- The stored number is `rowPack 482`. -/
theorem entries0482_eq : rowPack 482 = entries0482 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `483` of the mesh, as the kernel computes them. -/
noncomputable def entries0483 : ℕ := kernel_nat% (rowPack 483)

/-- The stored number is `rowPack 483`. -/
theorem entries0483_eq : rowPack 483 = entries0483 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `484` of the mesh, as the kernel computes them. -/
noncomputable def entries0484 : ℕ := kernel_nat% (rowPack 484)

/-- The stored number is `rowPack 484`. -/
theorem entries0484_eq : rowPack 484 = entries0484 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `485` of the mesh, as the kernel computes them. -/
noncomputable def entries0485 : ℕ := kernel_nat% (rowPack 485)

/-- The stored number is `rowPack 485`. -/
theorem entries0485_eq : rowPack 485 = entries0485 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `486` of the mesh, as the kernel computes them. -/
noncomputable def entries0486 : ℕ := kernel_nat% (rowPack 486)

/-- The stored number is `rowPack 486`. -/
theorem entries0486_eq : rowPack 486 = entries0486 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `487` of the mesh, as the kernel computes them. -/
noncomputable def entries0487 : ℕ := kernel_nat% (rowPack 487)

/-- The stored number is `rowPack 487`. -/
theorem entries0487_eq : rowPack 487 = entries0487 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
