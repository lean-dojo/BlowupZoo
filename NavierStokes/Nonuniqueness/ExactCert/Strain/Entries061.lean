/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests052

/-!
# The rows 488 to 495 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `488` to `495` of the mesh `β_j = j π / 2820`?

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

* `entries0488` to `entries0495` (one example, the November profile): the stored
  numbers.
* `entries0488_eq` to `entries0495_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `488` of the mesh, as the kernel computes them. -/
noncomputable def entries0488 : ℕ := kernel_nat% (rowPack 488)

/-- The stored number is `rowPack 488`. -/
theorem entries0488_eq : rowPack 488 = entries0488 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `489` of the mesh, as the kernel computes them. -/
noncomputable def entries0489 : ℕ := kernel_nat% (rowPack 489)

/-- The stored number is `rowPack 489`. -/
theorem entries0489_eq : rowPack 489 = entries0489 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `490` of the mesh, as the kernel computes them. -/
noncomputable def entries0490 : ℕ := kernel_nat% (rowPack 490)

/-- The stored number is `rowPack 490`. -/
theorem entries0490_eq : rowPack 490 = entries0490 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `491` of the mesh, as the kernel computes them. -/
noncomputable def entries0491 : ℕ := kernel_nat% (rowPack 491)

/-- The stored number is `rowPack 491`. -/
theorem entries0491_eq : rowPack 491 = entries0491 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `492` of the mesh, as the kernel computes them. -/
noncomputable def entries0492 : ℕ := kernel_nat% (rowPack 492)

/-- The stored number is `rowPack 492`. -/
theorem entries0492_eq : rowPack 492 = entries0492 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `493` of the mesh, as the kernel computes them. -/
noncomputable def entries0493 : ℕ := kernel_nat% (rowPack 493)

/-- The stored number is `rowPack 493`. -/
theorem entries0493_eq : rowPack 493 = entries0493 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `494` of the mesh, as the kernel computes them. -/
noncomputable def entries0494 : ℕ := kernel_nat% (rowPack 494)

/-- The stored number is `rowPack 494`. -/
theorem entries0494_eq : rowPack 494 = entries0494 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `495` of the mesh, as the kernel computes them. -/
noncomputable def entries0495 : ℕ := kernel_nat% (rowPack 495)

/-- The stored number is `rowPack 495`. -/
theorem entries0495_eq : rowPack 495 = entries0495 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
