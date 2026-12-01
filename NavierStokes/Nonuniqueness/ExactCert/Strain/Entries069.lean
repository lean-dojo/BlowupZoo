/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests060

/-!
# The rows 552 to 559 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `552` to `559` of the mesh `β_j = j π / 2820`?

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

* `entries0552` to `entries0559` (one example, the November profile): the stored
  numbers.
* `entries0552_eq` to `entries0559_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `552` of the mesh, as the kernel computes them. -/
noncomputable def entries0552 : ℕ := kernel_nat% (rowPack 552)

/-- The stored number is `rowPack 552`. -/
theorem entries0552_eq : rowPack 552 = entries0552 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `553` of the mesh, as the kernel computes them. -/
noncomputable def entries0553 : ℕ := kernel_nat% (rowPack 553)

/-- The stored number is `rowPack 553`. -/
theorem entries0553_eq : rowPack 553 = entries0553 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `554` of the mesh, as the kernel computes them. -/
noncomputable def entries0554 : ℕ := kernel_nat% (rowPack 554)

/-- The stored number is `rowPack 554`. -/
theorem entries0554_eq : rowPack 554 = entries0554 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `555` of the mesh, as the kernel computes them. -/
noncomputable def entries0555 : ℕ := kernel_nat% (rowPack 555)

/-- The stored number is `rowPack 555`. -/
theorem entries0555_eq : rowPack 555 = entries0555 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `556` of the mesh, as the kernel computes them. -/
noncomputable def entries0556 : ℕ := kernel_nat% (rowPack 556)

/-- The stored number is `rowPack 556`. -/
theorem entries0556_eq : rowPack 556 = entries0556 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `557` of the mesh, as the kernel computes them. -/
noncomputable def entries0557 : ℕ := kernel_nat% (rowPack 557)

/-- The stored number is `rowPack 557`. -/
theorem entries0557_eq : rowPack 557 = entries0557 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `558` of the mesh, as the kernel computes them. -/
noncomputable def entries0558 : ℕ := kernel_nat% (rowPack 558)

/-- The stored number is `rowPack 558`. -/
theorem entries0558_eq : rowPack 558 = entries0558 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `559` of the mesh, as the kernel computes them. -/
noncomputable def entries0559 : ℕ := kernel_nat% (rowPack 559)

/-- The stored number is `rowPack 559`. -/
theorem entries0559_eq : rowPack 559 = entries0559 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
