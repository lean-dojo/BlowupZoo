/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests033

/-!
# The rows 336 to 343 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `336` to `343` of the mesh `β_j = j π / 2820`?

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

* `entries0336` to `entries0343` (one example, the November profile): the stored
  numbers.
* `entries0336_eq` to `entries0343_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `336` of the mesh, as the kernel computes them. -/
noncomputable def entries0336 : ℕ := kernel_nat% (rowPack 336)

/-- The stored number is `rowPack 336`. -/
theorem entries0336_eq : rowPack 336 = entries0336 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `337` of the mesh, as the kernel computes them. -/
noncomputable def entries0337 : ℕ := kernel_nat% (rowPack 337)

/-- The stored number is `rowPack 337`. -/
theorem entries0337_eq : rowPack 337 = entries0337 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `338` of the mesh, as the kernel computes them. -/
noncomputable def entries0338 : ℕ := kernel_nat% (rowPack 338)

/-- The stored number is `rowPack 338`. -/
theorem entries0338_eq : rowPack 338 = entries0338 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `339` of the mesh, as the kernel computes them. -/
noncomputable def entries0339 : ℕ := kernel_nat% (rowPack 339)

/-- The stored number is `rowPack 339`. -/
theorem entries0339_eq : rowPack 339 = entries0339 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `340` of the mesh, as the kernel computes them. -/
noncomputable def entries0340 : ℕ := kernel_nat% (rowPack 340)

/-- The stored number is `rowPack 340`. -/
theorem entries0340_eq : rowPack 340 = entries0340 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `341` of the mesh, as the kernel computes them. -/
noncomputable def entries0341 : ℕ := kernel_nat% (rowPack 341)

/-- The stored number is `rowPack 341`. -/
theorem entries0341_eq : rowPack 341 = entries0341 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `342` of the mesh, as the kernel computes them. -/
noncomputable def entries0342 : ℕ := kernel_nat% (rowPack 342)

/-- The stored number is `rowPack 342`. -/
theorem entries0342_eq : rowPack 342 = entries0342 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `343` of the mesh, as the kernel computes them. -/
noncomputable def entries0343 : ℕ := kernel_nat% (rowPack 343)

/-- The stored number is `rowPack 343`. -/
theorem entries0343_eq : rowPack 343 = entries0343 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
