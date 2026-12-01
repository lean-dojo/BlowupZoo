/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests081

/-!
# The rows 720 to 727 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `720` to `727` of the mesh `β_j = j π / 2820`?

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

* `entries0720` to `entries0727` (one example, the November profile): the stored
  numbers.
* `entries0720_eq` to `entries0727_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `720` of the mesh, as the kernel computes them. -/
noncomputable def entries0720 : ℕ := kernel_nat% (rowPack 720)

/-- The stored number is `rowPack 720`. -/
theorem entries0720_eq : rowPack 720 = entries0720 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `721` of the mesh, as the kernel computes them. -/
noncomputable def entries0721 : ℕ := kernel_nat% (rowPack 721)

/-- The stored number is `rowPack 721`. -/
theorem entries0721_eq : rowPack 721 = entries0721 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `722` of the mesh, as the kernel computes them. -/
noncomputable def entries0722 : ℕ := kernel_nat% (rowPack 722)

/-- The stored number is `rowPack 722`. -/
theorem entries0722_eq : rowPack 722 = entries0722 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `723` of the mesh, as the kernel computes them. -/
noncomputable def entries0723 : ℕ := kernel_nat% (rowPack 723)

/-- The stored number is `rowPack 723`. -/
theorem entries0723_eq : rowPack 723 = entries0723 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `724` of the mesh, as the kernel computes them. -/
noncomputable def entries0724 : ℕ := kernel_nat% (rowPack 724)

/-- The stored number is `rowPack 724`. -/
theorem entries0724_eq : rowPack 724 = entries0724 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `725` of the mesh, as the kernel computes them. -/
noncomputable def entries0725 : ℕ := kernel_nat% (rowPack 725)

/-- The stored number is `rowPack 725`. -/
theorem entries0725_eq : rowPack 725 = entries0725 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `726` of the mesh, as the kernel computes them. -/
noncomputable def entries0726 : ℕ := kernel_nat% (rowPack 726)

/-- The stored number is `rowPack 726`. -/
theorem entries0726_eq : rowPack 726 = entries0726 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `727` of the mesh, as the kernel computes them. -/
noncomputable def entries0727 : ℕ := kernel_nat% (rowPack 727)

/-- The stored number is `rowPack 727`. -/
theorem entries0727_eq : rowPack 727 = entries0727 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
