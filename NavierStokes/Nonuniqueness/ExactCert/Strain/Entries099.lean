/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests090

/-!
# The rows 792 to 799 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `792` to `799` of the mesh `β_j = j π / 2820`?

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

* `entries0792` to `entries0799` (one example, the November profile): the stored
  numbers.
* `entries0792_eq` to `entries0799_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `792` of the mesh, as the kernel computes them. -/
noncomputable def entries0792 : ℕ := kernel_nat% (rowPack 792)

/-- The stored number is `rowPack 792`. -/
theorem entries0792_eq : rowPack 792 = entries0792 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `793` of the mesh, as the kernel computes them. -/
noncomputable def entries0793 : ℕ := kernel_nat% (rowPack 793)

/-- The stored number is `rowPack 793`. -/
theorem entries0793_eq : rowPack 793 = entries0793 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `794` of the mesh, as the kernel computes them. -/
noncomputable def entries0794 : ℕ := kernel_nat% (rowPack 794)

/-- The stored number is `rowPack 794`. -/
theorem entries0794_eq : rowPack 794 = entries0794 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `795` of the mesh, as the kernel computes them. -/
noncomputable def entries0795 : ℕ := kernel_nat% (rowPack 795)

/-- The stored number is `rowPack 795`. -/
theorem entries0795_eq : rowPack 795 = entries0795 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `796` of the mesh, as the kernel computes them. -/
noncomputable def entries0796 : ℕ := kernel_nat% (rowPack 796)

/-- The stored number is `rowPack 796`. -/
theorem entries0796_eq : rowPack 796 = entries0796 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `797` of the mesh, as the kernel computes them. -/
noncomputable def entries0797 : ℕ := kernel_nat% (rowPack 797)

/-- The stored number is `rowPack 797`. -/
theorem entries0797_eq : rowPack 797 = entries0797 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `798` of the mesh, as the kernel computes them. -/
noncomputable def entries0798 : ℕ := kernel_nat% (rowPack 798)

/-- The stored number is `rowPack 798`. -/
theorem entries0798_eq : rowPack 798 = entries0798 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `799` of the mesh, as the kernel computes them. -/
noncomputable def entries0799 : ℕ := kernel_nat% (rowPack 799)

/-- The stored number is `rowPack 799`. -/
theorem entries0799_eq : rowPack 799 = entries0799 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
