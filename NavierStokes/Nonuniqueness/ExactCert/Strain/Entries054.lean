/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests045

/-!
# The rows 432 to 439 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `432` to `439` of the mesh `β_j = j π / 2820`?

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

* `entries0432` to `entries0439` (one example, the November profile): the stored
  numbers.
* `entries0432_eq` to `entries0439_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `432` of the mesh, as the kernel computes them. -/
noncomputable def entries0432 : ℕ := kernel_nat% (rowPack 432)

/-- The stored number is `rowPack 432`. -/
theorem entries0432_eq : rowPack 432 = entries0432 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `433` of the mesh, as the kernel computes them. -/
noncomputable def entries0433 : ℕ := kernel_nat% (rowPack 433)

/-- The stored number is `rowPack 433`. -/
theorem entries0433_eq : rowPack 433 = entries0433 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `434` of the mesh, as the kernel computes them. -/
noncomputable def entries0434 : ℕ := kernel_nat% (rowPack 434)

/-- The stored number is `rowPack 434`. -/
theorem entries0434_eq : rowPack 434 = entries0434 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `435` of the mesh, as the kernel computes them. -/
noncomputable def entries0435 : ℕ := kernel_nat% (rowPack 435)

/-- The stored number is `rowPack 435`. -/
theorem entries0435_eq : rowPack 435 = entries0435 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `436` of the mesh, as the kernel computes them. -/
noncomputable def entries0436 : ℕ := kernel_nat% (rowPack 436)

/-- The stored number is `rowPack 436`. -/
theorem entries0436_eq : rowPack 436 = entries0436 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `437` of the mesh, as the kernel computes them. -/
noncomputable def entries0437 : ℕ := kernel_nat% (rowPack 437)

/-- The stored number is `rowPack 437`. -/
theorem entries0437_eq : rowPack 437 = entries0437 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `438` of the mesh, as the kernel computes them. -/
noncomputable def entries0438 : ℕ := kernel_nat% (rowPack 438)

/-- The stored number is `rowPack 438`. -/
theorem entries0438_eq : rowPack 438 = entries0438 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `439` of the mesh, as the kernel computes them. -/
noncomputable def entries0439 : ℕ := kernel_nat% (rowPack 439)

/-- The stored number is `rowPack 439`. -/
theorem entries0439_eq : rowPack 439 = entries0439 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
