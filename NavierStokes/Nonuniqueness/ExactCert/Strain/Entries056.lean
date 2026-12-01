/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests047

/-!
# The rows 448 to 455 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `448` to `455` of the mesh `β_j = j π / 2820`?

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

* `entries0448` to `entries0455` (one example, the November profile): the stored
  numbers.
* `entries0448_eq` to `entries0455_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `448` of the mesh, as the kernel computes them. -/
noncomputable def entries0448 : ℕ := kernel_nat% (rowPack 448)

/-- The stored number is `rowPack 448`. -/
theorem entries0448_eq : rowPack 448 = entries0448 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `449` of the mesh, as the kernel computes them. -/
noncomputable def entries0449 : ℕ := kernel_nat% (rowPack 449)

/-- The stored number is `rowPack 449`. -/
theorem entries0449_eq : rowPack 449 = entries0449 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `450` of the mesh, as the kernel computes them. -/
noncomputable def entries0450 : ℕ := kernel_nat% (rowPack 450)

/-- The stored number is `rowPack 450`. -/
theorem entries0450_eq : rowPack 450 = entries0450 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `451` of the mesh, as the kernel computes them. -/
noncomputable def entries0451 : ℕ := kernel_nat% (rowPack 451)

/-- The stored number is `rowPack 451`. -/
theorem entries0451_eq : rowPack 451 = entries0451 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `452` of the mesh, as the kernel computes them. -/
noncomputable def entries0452 : ℕ := kernel_nat% (rowPack 452)

/-- The stored number is `rowPack 452`. -/
theorem entries0452_eq : rowPack 452 = entries0452 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `453` of the mesh, as the kernel computes them. -/
noncomputable def entries0453 : ℕ := kernel_nat% (rowPack 453)

/-- The stored number is `rowPack 453`. -/
theorem entries0453_eq : rowPack 453 = entries0453 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `454` of the mesh, as the kernel computes them. -/
noncomputable def entries0454 : ℕ := kernel_nat% (rowPack 454)

/-- The stored number is `rowPack 454`. -/
theorem entries0454_eq : rowPack 454 = entries0454 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `455` of the mesh, as the kernel computes them. -/
noncomputable def entries0455 : ℕ := kernel_nat% (rowPack 455)

/-- The stored number is `rowPack 455`. -/
theorem entries0455_eq : rowPack 455 = entries0455 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
