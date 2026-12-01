/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests154

/-!
# The rows 1304 to 1311 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1304` to `1311` of the mesh `β_j = j π / 2820`?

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

* `entries1304` to `entries1311` (one example, the November profile): the stored
  numbers.
* `entries1304_eq` to `entries1311_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1304` of the mesh, as the kernel computes them. -/
noncomputable def entries1304 : ℕ := kernel_nat% (rowPack 1304)

/-- The stored number is `rowPack 1304`. -/
theorem entries1304_eq : rowPack 1304 = entries1304 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1305` of the mesh, as the kernel computes them. -/
noncomputable def entries1305 : ℕ := kernel_nat% (rowPack 1305)

/-- The stored number is `rowPack 1305`. -/
theorem entries1305_eq : rowPack 1305 = entries1305 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1306` of the mesh, as the kernel computes them. -/
noncomputable def entries1306 : ℕ := kernel_nat% (rowPack 1306)

/-- The stored number is `rowPack 1306`. -/
theorem entries1306_eq : rowPack 1306 = entries1306 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1307` of the mesh, as the kernel computes them. -/
noncomputable def entries1307 : ℕ := kernel_nat% (rowPack 1307)

/-- The stored number is `rowPack 1307`. -/
theorem entries1307_eq : rowPack 1307 = entries1307 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1308` of the mesh, as the kernel computes them. -/
noncomputable def entries1308 : ℕ := kernel_nat% (rowPack 1308)

/-- The stored number is `rowPack 1308`. -/
theorem entries1308_eq : rowPack 1308 = entries1308 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1309` of the mesh, as the kernel computes them. -/
noncomputable def entries1309 : ℕ := kernel_nat% (rowPack 1309)

/-- The stored number is `rowPack 1309`. -/
theorem entries1309_eq : rowPack 1309 = entries1309 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1310` of the mesh, as the kernel computes them. -/
noncomputable def entries1310 : ℕ := kernel_nat% (rowPack 1310)

/-- The stored number is `rowPack 1310`. -/
theorem entries1310_eq : rowPack 1310 = entries1310 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1311` of the mesh, as the kernel computes them. -/
noncomputable def entries1311 : ℕ := kernel_nat% (rowPack 1311)

/-- The stored number is `rowPack 1311`. -/
theorem entries1311_eq : rowPack 1311 = entries1311 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
