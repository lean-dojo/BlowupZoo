/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests041

/-!
# The rows 400 to 407 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `400` to `407` of the mesh `β_j = j π / 2820`?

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

* `entries0400` to `entries0407` (one example, the November profile): the stored
  numbers.
* `entries0400_eq` to `entries0407_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `400` of the mesh, as the kernel computes them. -/
noncomputable def entries0400 : ℕ := kernel_nat% (rowPack 400)

/-- The stored number is `rowPack 400`. -/
theorem entries0400_eq : rowPack 400 = entries0400 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `401` of the mesh, as the kernel computes them. -/
noncomputable def entries0401 : ℕ := kernel_nat% (rowPack 401)

/-- The stored number is `rowPack 401`. -/
theorem entries0401_eq : rowPack 401 = entries0401 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `402` of the mesh, as the kernel computes them. -/
noncomputable def entries0402 : ℕ := kernel_nat% (rowPack 402)

/-- The stored number is `rowPack 402`. -/
theorem entries0402_eq : rowPack 402 = entries0402 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `403` of the mesh, as the kernel computes them. -/
noncomputable def entries0403 : ℕ := kernel_nat% (rowPack 403)

/-- The stored number is `rowPack 403`. -/
theorem entries0403_eq : rowPack 403 = entries0403 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `404` of the mesh, as the kernel computes them. -/
noncomputable def entries0404 : ℕ := kernel_nat% (rowPack 404)

/-- The stored number is `rowPack 404`. -/
theorem entries0404_eq : rowPack 404 = entries0404 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `405` of the mesh, as the kernel computes them. -/
noncomputable def entries0405 : ℕ := kernel_nat% (rowPack 405)

/-- The stored number is `rowPack 405`. -/
theorem entries0405_eq : rowPack 405 = entries0405 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `406` of the mesh, as the kernel computes them. -/
noncomputable def entries0406 : ℕ := kernel_nat% (rowPack 406)

/-- The stored number is `rowPack 406`. -/
theorem entries0406_eq : rowPack 406 = entries0406 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `407` of the mesh, as the kernel computes them. -/
noncomputable def entries0407 : ℕ := kernel_nat% (rowPack 407)

/-- The stored number is `rowPack 407`. -/
theorem entries0407_eq : rowPack 407 = entries0407 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
