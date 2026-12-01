/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests152

/-!
# The rows 1288 to 1295 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1288` to `1295` of the mesh `β_j = j π / 2820`?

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

* `entries1288` to `entries1295` (one example, the November profile): the stored
  numbers.
* `entries1288_eq` to `entries1295_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1288` of the mesh, as the kernel computes them. -/
noncomputable def entries1288 : ℕ := kernel_nat% (rowPack 1288)

/-- The stored number is `rowPack 1288`. -/
theorem entries1288_eq : rowPack 1288 = entries1288 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1289` of the mesh, as the kernel computes them. -/
noncomputable def entries1289 : ℕ := kernel_nat% (rowPack 1289)

/-- The stored number is `rowPack 1289`. -/
theorem entries1289_eq : rowPack 1289 = entries1289 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1290` of the mesh, as the kernel computes them. -/
noncomputable def entries1290 : ℕ := kernel_nat% (rowPack 1290)

/-- The stored number is `rowPack 1290`. -/
theorem entries1290_eq : rowPack 1290 = entries1290 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1291` of the mesh, as the kernel computes them. -/
noncomputable def entries1291 : ℕ := kernel_nat% (rowPack 1291)

/-- The stored number is `rowPack 1291`. -/
theorem entries1291_eq : rowPack 1291 = entries1291 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1292` of the mesh, as the kernel computes them. -/
noncomputable def entries1292 : ℕ := kernel_nat% (rowPack 1292)

/-- The stored number is `rowPack 1292`. -/
theorem entries1292_eq : rowPack 1292 = entries1292 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1293` of the mesh, as the kernel computes them. -/
noncomputable def entries1293 : ℕ := kernel_nat% (rowPack 1293)

/-- The stored number is `rowPack 1293`. -/
theorem entries1293_eq : rowPack 1293 = entries1293 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1294` of the mesh, as the kernel computes them. -/
noncomputable def entries1294 : ℕ := kernel_nat% (rowPack 1294)

/-- The stored number is `rowPack 1294`. -/
theorem entries1294_eq : rowPack 1294 = entries1294 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1295` of the mesh, as the kernel computes them. -/
noncomputable def entries1295 : ℕ := kernel_nat% (rowPack 1295)

/-- The stored number is `rowPack 1295`. -/
theorem entries1295_eq : rowPack 1295 = entries1295 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
