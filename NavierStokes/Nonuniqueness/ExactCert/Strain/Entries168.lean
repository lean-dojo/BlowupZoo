/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests159

/-!
# The rows 1344 to 1351 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1344` to `1351` of the mesh `β_j = j π / 2820`?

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

* `entries1344` to `entries1351` (one example, the November profile): the stored
  numbers.
* `entries1344_eq` to `entries1351_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1344` of the mesh, as the kernel computes them. -/
noncomputable def entries1344 : ℕ := kernel_nat% (rowPack 1344)

/-- The stored number is `rowPack 1344`. -/
theorem entries1344_eq : rowPack 1344 = entries1344 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1345` of the mesh, as the kernel computes them. -/
noncomputable def entries1345 : ℕ := kernel_nat% (rowPack 1345)

/-- The stored number is `rowPack 1345`. -/
theorem entries1345_eq : rowPack 1345 = entries1345 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1346` of the mesh, as the kernel computes them. -/
noncomputable def entries1346 : ℕ := kernel_nat% (rowPack 1346)

/-- The stored number is `rowPack 1346`. -/
theorem entries1346_eq : rowPack 1346 = entries1346 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1347` of the mesh, as the kernel computes them. -/
noncomputable def entries1347 : ℕ := kernel_nat% (rowPack 1347)

/-- The stored number is `rowPack 1347`. -/
theorem entries1347_eq : rowPack 1347 = entries1347 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1348` of the mesh, as the kernel computes them. -/
noncomputable def entries1348 : ℕ := kernel_nat% (rowPack 1348)

/-- The stored number is `rowPack 1348`. -/
theorem entries1348_eq : rowPack 1348 = entries1348 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1349` of the mesh, as the kernel computes them. -/
noncomputable def entries1349 : ℕ := kernel_nat% (rowPack 1349)

/-- The stored number is `rowPack 1349`. -/
theorem entries1349_eq : rowPack 1349 = entries1349 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1350` of the mesh, as the kernel computes them. -/
noncomputable def entries1350 : ℕ := kernel_nat% (rowPack 1350)

/-- The stored number is `rowPack 1350`. -/
theorem entries1350_eq : rowPack 1350 = entries1350 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1351` of the mesh, as the kernel computes them. -/
noncomputable def entries1351 : ℕ := kernel_nat% (rowPack 1351)

/-- The stored number is `rowPack 1351`. -/
theorem entries1351_eq : rowPack 1351 = entries1351 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
