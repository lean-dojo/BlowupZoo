/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests077

/-!
# The rows 688 to 695 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `688` to `695` of the mesh `β_j = j π / 2820`?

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

* `entries0688` to `entries0695` (one example, the November profile): the stored
  numbers.
* `entries0688_eq` to `entries0695_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `688` of the mesh, as the kernel computes them. -/
noncomputable def entries0688 : ℕ := kernel_nat% (rowPack 688)

/-- The stored number is `rowPack 688`. -/
theorem entries0688_eq : rowPack 688 = entries0688 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `689` of the mesh, as the kernel computes them. -/
noncomputable def entries0689 : ℕ := kernel_nat% (rowPack 689)

/-- The stored number is `rowPack 689`. -/
theorem entries0689_eq : rowPack 689 = entries0689 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `690` of the mesh, as the kernel computes them. -/
noncomputable def entries0690 : ℕ := kernel_nat% (rowPack 690)

/-- The stored number is `rowPack 690`. -/
theorem entries0690_eq : rowPack 690 = entries0690 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `691` of the mesh, as the kernel computes them. -/
noncomputable def entries0691 : ℕ := kernel_nat% (rowPack 691)

/-- The stored number is `rowPack 691`. -/
theorem entries0691_eq : rowPack 691 = entries0691 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `692` of the mesh, as the kernel computes them. -/
noncomputable def entries0692 : ℕ := kernel_nat% (rowPack 692)

/-- The stored number is `rowPack 692`. -/
theorem entries0692_eq : rowPack 692 = entries0692 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `693` of the mesh, as the kernel computes them. -/
noncomputable def entries0693 : ℕ := kernel_nat% (rowPack 693)

/-- The stored number is `rowPack 693`. -/
theorem entries0693_eq : rowPack 693 = entries0693 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `694` of the mesh, as the kernel computes them. -/
noncomputable def entries0694 : ℕ := kernel_nat% (rowPack 694)

/-- The stored number is `rowPack 694`. -/
theorem entries0694_eq : rowPack 694 = entries0694 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `695` of the mesh, as the kernel computes them. -/
noncomputable def entries0695 : ℕ := kernel_nat% (rowPack 695)

/-- The stored number is `rowPack 695`. -/
theorem entries0695_eq : rowPack 695 = entries0695 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
