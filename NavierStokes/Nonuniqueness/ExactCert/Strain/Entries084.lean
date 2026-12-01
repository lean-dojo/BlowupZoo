/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests075

/-!
# The rows 672 to 679 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `672` to `679` of the mesh `β_j = j π / 2820`?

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

* `entries0672` to `entries0679` (one example, the November profile): the stored
  numbers.
* `entries0672_eq` to `entries0679_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `672` of the mesh, as the kernel computes them. -/
noncomputable def entries0672 : ℕ := kernel_nat% (rowPack 672)

/-- The stored number is `rowPack 672`. -/
theorem entries0672_eq : rowPack 672 = entries0672 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `673` of the mesh, as the kernel computes them. -/
noncomputable def entries0673 : ℕ := kernel_nat% (rowPack 673)

/-- The stored number is `rowPack 673`. -/
theorem entries0673_eq : rowPack 673 = entries0673 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `674` of the mesh, as the kernel computes them. -/
noncomputable def entries0674 : ℕ := kernel_nat% (rowPack 674)

/-- The stored number is `rowPack 674`. -/
theorem entries0674_eq : rowPack 674 = entries0674 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `675` of the mesh, as the kernel computes them. -/
noncomputable def entries0675 : ℕ := kernel_nat% (rowPack 675)

/-- The stored number is `rowPack 675`. -/
theorem entries0675_eq : rowPack 675 = entries0675 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `676` of the mesh, as the kernel computes them. -/
noncomputable def entries0676 : ℕ := kernel_nat% (rowPack 676)

/-- The stored number is `rowPack 676`. -/
theorem entries0676_eq : rowPack 676 = entries0676 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `677` of the mesh, as the kernel computes them. -/
noncomputable def entries0677 : ℕ := kernel_nat% (rowPack 677)

/-- The stored number is `rowPack 677`. -/
theorem entries0677_eq : rowPack 677 = entries0677 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `678` of the mesh, as the kernel computes them. -/
noncomputable def entries0678 : ℕ := kernel_nat% (rowPack 678)

/-- The stored number is `rowPack 678`. -/
theorem entries0678_eq : rowPack 678 = entries0678 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `679` of the mesh, as the kernel computes them. -/
noncomputable def entries0679 : ℕ := kernel_nat% (rowPack 679)

/-- The stored number is `rowPack 679`. -/
theorem entries0679_eq : rowPack 679 = entries0679 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
