/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests068

/-!
# The rows 616 to 623 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `616` to `623` of the mesh `β_j = j π / 2820`?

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

* `entries0616` to `entries0623` (one example, the November profile): the stored
  numbers.
* `entries0616_eq` to `entries0623_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `616` of the mesh, as the kernel computes them. -/
noncomputable def entries0616 : ℕ := kernel_nat% (rowPack 616)

/-- The stored number is `rowPack 616`. -/
theorem entries0616_eq : rowPack 616 = entries0616 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `617` of the mesh, as the kernel computes them. -/
noncomputable def entries0617 : ℕ := kernel_nat% (rowPack 617)

/-- The stored number is `rowPack 617`. -/
theorem entries0617_eq : rowPack 617 = entries0617 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `618` of the mesh, as the kernel computes them. -/
noncomputable def entries0618 : ℕ := kernel_nat% (rowPack 618)

/-- The stored number is `rowPack 618`. -/
theorem entries0618_eq : rowPack 618 = entries0618 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `619` of the mesh, as the kernel computes them. -/
noncomputable def entries0619 : ℕ := kernel_nat% (rowPack 619)

/-- The stored number is `rowPack 619`. -/
theorem entries0619_eq : rowPack 619 = entries0619 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `620` of the mesh, as the kernel computes them. -/
noncomputable def entries0620 : ℕ := kernel_nat% (rowPack 620)

/-- The stored number is `rowPack 620`. -/
theorem entries0620_eq : rowPack 620 = entries0620 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `621` of the mesh, as the kernel computes them. -/
noncomputable def entries0621 : ℕ := kernel_nat% (rowPack 621)

/-- The stored number is `rowPack 621`. -/
theorem entries0621_eq : rowPack 621 = entries0621 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `622` of the mesh, as the kernel computes them. -/
noncomputable def entries0622 : ℕ := kernel_nat% (rowPack 622)

/-- The stored number is `rowPack 622`. -/
theorem entries0622_eq : rowPack 622 = entries0622 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `623` of the mesh, as the kernel computes them. -/
noncomputable def entries0623 : ℕ := kernel_nat% (rowPack 623)

/-- The stored number is `rowPack 623`. -/
theorem entries0623_eq : rowPack 623 = entries0623 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
