/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests040

/-!
# The rows 392 to 399 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `392` to `399` of the mesh `β_j = j π / 2820`?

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

* `entries0392` to `entries0399` (one example, the November profile): the stored
  numbers.
* `entries0392_eq` to `entries0399_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `392` of the mesh, as the kernel computes them. -/
noncomputable def entries0392 : ℕ := kernel_nat% (rowPack 392)

/-- The stored number is `rowPack 392`. -/
theorem entries0392_eq : rowPack 392 = entries0392 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `393` of the mesh, as the kernel computes them. -/
noncomputable def entries0393 : ℕ := kernel_nat% (rowPack 393)

/-- The stored number is `rowPack 393`. -/
theorem entries0393_eq : rowPack 393 = entries0393 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `394` of the mesh, as the kernel computes them. -/
noncomputable def entries0394 : ℕ := kernel_nat% (rowPack 394)

/-- The stored number is `rowPack 394`. -/
theorem entries0394_eq : rowPack 394 = entries0394 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `395` of the mesh, as the kernel computes them. -/
noncomputable def entries0395 : ℕ := kernel_nat% (rowPack 395)

/-- The stored number is `rowPack 395`. -/
theorem entries0395_eq : rowPack 395 = entries0395 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `396` of the mesh, as the kernel computes them. -/
noncomputable def entries0396 : ℕ := kernel_nat% (rowPack 396)

/-- The stored number is `rowPack 396`. -/
theorem entries0396_eq : rowPack 396 = entries0396 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `397` of the mesh, as the kernel computes them. -/
noncomputable def entries0397 : ℕ := kernel_nat% (rowPack 397)

/-- The stored number is `rowPack 397`. -/
theorem entries0397_eq : rowPack 397 = entries0397 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `398` of the mesh, as the kernel computes them. -/
noncomputable def entries0398 : ℕ := kernel_nat% (rowPack 398)

/-- The stored number is `rowPack 398`. -/
theorem entries0398_eq : rowPack 398 = entries0398 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `399` of the mesh, as the kernel computes them. -/
noncomputable def entries0399 : ℕ := kernel_nat% (rowPack 399)

/-- The stored number is `rowPack 399`. -/
theorem entries0399_eq : rowPack 399 = entries0399 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
