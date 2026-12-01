/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests050

/-!
# The rows 472 to 479 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `472` to `479` of the mesh `β_j = j π / 2820`?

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

* `entries0472` to `entries0479` (one example, the November profile): the stored
  numbers.
* `entries0472_eq` to `entries0479_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `472` of the mesh, as the kernel computes them. -/
noncomputable def entries0472 : ℕ := kernel_nat% (rowPack 472)

/-- The stored number is `rowPack 472`. -/
theorem entries0472_eq : rowPack 472 = entries0472 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `473` of the mesh, as the kernel computes them. -/
noncomputable def entries0473 : ℕ := kernel_nat% (rowPack 473)

/-- The stored number is `rowPack 473`. -/
theorem entries0473_eq : rowPack 473 = entries0473 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `474` of the mesh, as the kernel computes them. -/
noncomputable def entries0474 : ℕ := kernel_nat% (rowPack 474)

/-- The stored number is `rowPack 474`. -/
theorem entries0474_eq : rowPack 474 = entries0474 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `475` of the mesh, as the kernel computes them. -/
noncomputable def entries0475 : ℕ := kernel_nat% (rowPack 475)

/-- The stored number is `rowPack 475`. -/
theorem entries0475_eq : rowPack 475 = entries0475 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `476` of the mesh, as the kernel computes them. -/
noncomputable def entries0476 : ℕ := kernel_nat% (rowPack 476)

/-- The stored number is `rowPack 476`. -/
theorem entries0476_eq : rowPack 476 = entries0476 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `477` of the mesh, as the kernel computes them. -/
noncomputable def entries0477 : ℕ := kernel_nat% (rowPack 477)

/-- The stored number is `rowPack 477`. -/
theorem entries0477_eq : rowPack 477 = entries0477 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `478` of the mesh, as the kernel computes them. -/
noncomputable def entries0478 : ℕ := kernel_nat% (rowPack 478)

/-- The stored number is `rowPack 478`. -/
theorem entries0478_eq : rowPack 478 = entries0478 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `479` of the mesh, as the kernel computes them. -/
noncomputable def entries0479 : ℕ := kernel_nat% (rowPack 479)

/-- The stored number is `rowPack 479`. -/
theorem entries0479_eq : rowPack 479 = entries0479 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
