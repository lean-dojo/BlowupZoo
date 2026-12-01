/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests073

/-!
# The rows 656 to 663 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `656` to `663` of the mesh `β_j = j π / 2820`?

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

* `entries0656` to `entries0663` (one example, the November profile): the stored
  numbers.
* `entries0656_eq` to `entries0663_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `656` of the mesh, as the kernel computes them. -/
noncomputable def entries0656 : ℕ := kernel_nat% (rowPack 656)

/-- The stored number is `rowPack 656`. -/
theorem entries0656_eq : rowPack 656 = entries0656 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `657` of the mesh, as the kernel computes them. -/
noncomputable def entries0657 : ℕ := kernel_nat% (rowPack 657)

/-- The stored number is `rowPack 657`. -/
theorem entries0657_eq : rowPack 657 = entries0657 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `658` of the mesh, as the kernel computes them. -/
noncomputable def entries0658 : ℕ := kernel_nat% (rowPack 658)

/-- The stored number is `rowPack 658`. -/
theorem entries0658_eq : rowPack 658 = entries0658 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `659` of the mesh, as the kernel computes them. -/
noncomputable def entries0659 : ℕ := kernel_nat% (rowPack 659)

/-- The stored number is `rowPack 659`. -/
theorem entries0659_eq : rowPack 659 = entries0659 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `660` of the mesh, as the kernel computes them. -/
noncomputable def entries0660 : ℕ := kernel_nat% (rowPack 660)

/-- The stored number is `rowPack 660`. -/
theorem entries0660_eq : rowPack 660 = entries0660 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `661` of the mesh, as the kernel computes them. -/
noncomputable def entries0661 : ℕ := kernel_nat% (rowPack 661)

/-- The stored number is `rowPack 661`. -/
theorem entries0661_eq : rowPack 661 = entries0661 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `662` of the mesh, as the kernel computes them. -/
noncomputable def entries0662 : ℕ := kernel_nat% (rowPack 662)

/-- The stored number is `rowPack 662`. -/
theorem entries0662_eq : rowPack 662 = entries0662 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `663` of the mesh, as the kernel computes them. -/
noncomputable def entries0663 : ℕ := kernel_nat% (rowPack 663)

/-- The stored number is `rowPack 663`. -/
theorem entries0663_eq : rowPack 663 = entries0663 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
