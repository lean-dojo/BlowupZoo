/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests079

/-!
# The rows 704 to 711 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `704` to `711` of the mesh `β_j = j π / 2820`?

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

* `entries0704` to `entries0711` (one example, the November profile): the stored
  numbers.
* `entries0704_eq` to `entries0711_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `704` of the mesh, as the kernel computes them. -/
noncomputable def entries0704 : ℕ := kernel_nat% (rowPack 704)

/-- The stored number is `rowPack 704`. -/
theorem entries0704_eq : rowPack 704 = entries0704 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `705` of the mesh, as the kernel computes them. -/
noncomputable def entries0705 : ℕ := kernel_nat% (rowPack 705)

/-- The stored number is `rowPack 705`. -/
theorem entries0705_eq : rowPack 705 = entries0705 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `706` of the mesh, as the kernel computes them. -/
noncomputable def entries0706 : ℕ := kernel_nat% (rowPack 706)

/-- The stored number is `rowPack 706`. -/
theorem entries0706_eq : rowPack 706 = entries0706 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `707` of the mesh, as the kernel computes them. -/
noncomputable def entries0707 : ℕ := kernel_nat% (rowPack 707)

/-- The stored number is `rowPack 707`. -/
theorem entries0707_eq : rowPack 707 = entries0707 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `708` of the mesh, as the kernel computes them. -/
noncomputable def entries0708 : ℕ := kernel_nat% (rowPack 708)

/-- The stored number is `rowPack 708`. -/
theorem entries0708_eq : rowPack 708 = entries0708 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `709` of the mesh, as the kernel computes them. -/
noncomputable def entries0709 : ℕ := kernel_nat% (rowPack 709)

/-- The stored number is `rowPack 709`. -/
theorem entries0709_eq : rowPack 709 = entries0709 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `710` of the mesh, as the kernel computes them. -/
noncomputable def entries0710 : ℕ := kernel_nat% (rowPack 710)

/-- The stored number is `rowPack 710`. -/
theorem entries0710_eq : rowPack 710 = entries0710 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `711` of the mesh, as the kernel computes them. -/
noncomputable def entries0711 : ℕ := kernel_nat% (rowPack 711)

/-- The stored number is `rowPack 711`. -/
theorem entries0711_eq : rowPack 711 = entries0711 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
