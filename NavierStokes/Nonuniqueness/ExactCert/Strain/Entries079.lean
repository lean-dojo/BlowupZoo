/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests070

/-!
# The rows 632 to 639 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `632` to `639` of the mesh `β_j = j π / 2820`?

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

* `entries0632` to `entries0639` (one example, the November profile): the stored
  numbers.
* `entries0632_eq` to `entries0639_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `632` of the mesh, as the kernel computes them. -/
noncomputable def entries0632 : ℕ := kernel_nat% (rowPack 632)

/-- The stored number is `rowPack 632`. -/
theorem entries0632_eq : rowPack 632 = entries0632 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `633` of the mesh, as the kernel computes them. -/
noncomputable def entries0633 : ℕ := kernel_nat% (rowPack 633)

/-- The stored number is `rowPack 633`. -/
theorem entries0633_eq : rowPack 633 = entries0633 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `634` of the mesh, as the kernel computes them. -/
noncomputable def entries0634 : ℕ := kernel_nat% (rowPack 634)

/-- The stored number is `rowPack 634`. -/
theorem entries0634_eq : rowPack 634 = entries0634 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `635` of the mesh, as the kernel computes them. -/
noncomputable def entries0635 : ℕ := kernel_nat% (rowPack 635)

/-- The stored number is `rowPack 635`. -/
theorem entries0635_eq : rowPack 635 = entries0635 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `636` of the mesh, as the kernel computes them. -/
noncomputable def entries0636 : ℕ := kernel_nat% (rowPack 636)

/-- The stored number is `rowPack 636`. -/
theorem entries0636_eq : rowPack 636 = entries0636 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `637` of the mesh, as the kernel computes them. -/
noncomputable def entries0637 : ℕ := kernel_nat% (rowPack 637)

/-- The stored number is `rowPack 637`. -/
theorem entries0637_eq : rowPack 637 = entries0637 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `638` of the mesh, as the kernel computes them. -/
noncomputable def entries0638 : ℕ := kernel_nat% (rowPack 638)

/-- The stored number is `rowPack 638`. -/
theorem entries0638_eq : rowPack 638 = entries0638 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `639` of the mesh, as the kernel computes them. -/
noncomputable def entries0639 : ℕ := kernel_nat% (rowPack 639)

/-- The stored number is `rowPack 639`. -/
theorem entries0639_eq : rowPack 639 = entries0639 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
