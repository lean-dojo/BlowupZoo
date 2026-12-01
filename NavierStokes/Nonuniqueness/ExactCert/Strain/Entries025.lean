/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests016

/-!
# The rows 200 to 207 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `200` to `207` of the mesh `β_j = j π / 2820`?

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

* `entries0200` to `entries0207` (one example, the November profile): the stored
  numbers.
* `entries0200_eq` to `entries0207_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `200` of the mesh, as the kernel computes them. -/
noncomputable def entries0200 : ℕ := kernel_nat% (rowPack 200)

/-- The stored number is `rowPack 200`. -/
theorem entries0200_eq : rowPack 200 = entries0200 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `201` of the mesh, as the kernel computes them. -/
noncomputable def entries0201 : ℕ := kernel_nat% (rowPack 201)

/-- The stored number is `rowPack 201`. -/
theorem entries0201_eq : rowPack 201 = entries0201 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `202` of the mesh, as the kernel computes them. -/
noncomputable def entries0202 : ℕ := kernel_nat% (rowPack 202)

/-- The stored number is `rowPack 202`. -/
theorem entries0202_eq : rowPack 202 = entries0202 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `203` of the mesh, as the kernel computes them. -/
noncomputable def entries0203 : ℕ := kernel_nat% (rowPack 203)

/-- The stored number is `rowPack 203`. -/
theorem entries0203_eq : rowPack 203 = entries0203 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `204` of the mesh, as the kernel computes them. -/
noncomputable def entries0204 : ℕ := kernel_nat% (rowPack 204)

/-- The stored number is `rowPack 204`. -/
theorem entries0204_eq : rowPack 204 = entries0204 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `205` of the mesh, as the kernel computes them. -/
noncomputable def entries0205 : ℕ := kernel_nat% (rowPack 205)

/-- The stored number is `rowPack 205`. -/
theorem entries0205_eq : rowPack 205 = entries0205 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `206` of the mesh, as the kernel computes them. -/
noncomputable def entries0206 : ℕ := kernel_nat% (rowPack 206)

/-- The stored number is `rowPack 206`. -/
theorem entries0206_eq : rowPack 206 = entries0206 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `207` of the mesh, as the kernel computes them. -/
noncomputable def entries0207 : ℕ := kernel_nat% (rowPack 207)

/-- The stored number is `rowPack 207`. -/
theorem entries0207_eq : rowPack 207 = entries0207 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
