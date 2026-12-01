/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests165

/-!
# The rows 1392 to 1399 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1392` to `1399` of the mesh `β_j = j π / 2820`?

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

* `entries1392` to `entries1399` (one example, the November profile): the stored
  numbers.
* `entries1392_eq` to `entries1399_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1392` of the mesh, as the kernel computes them. -/
noncomputable def entries1392 : ℕ := kernel_nat% (rowPack 1392)

/-- The stored number is `rowPack 1392`. -/
theorem entries1392_eq : rowPack 1392 = entries1392 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1393` of the mesh, as the kernel computes them. -/
noncomputable def entries1393 : ℕ := kernel_nat% (rowPack 1393)

/-- The stored number is `rowPack 1393`. -/
theorem entries1393_eq : rowPack 1393 = entries1393 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1394` of the mesh, as the kernel computes them. -/
noncomputable def entries1394 : ℕ := kernel_nat% (rowPack 1394)

/-- The stored number is `rowPack 1394`. -/
theorem entries1394_eq : rowPack 1394 = entries1394 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1395` of the mesh, as the kernel computes them. -/
noncomputable def entries1395 : ℕ := kernel_nat% (rowPack 1395)

/-- The stored number is `rowPack 1395`. -/
theorem entries1395_eq : rowPack 1395 = entries1395 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1396` of the mesh, as the kernel computes them. -/
noncomputable def entries1396 : ℕ := kernel_nat% (rowPack 1396)

/-- The stored number is `rowPack 1396`. -/
theorem entries1396_eq : rowPack 1396 = entries1396 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1397` of the mesh, as the kernel computes them. -/
noncomputable def entries1397 : ℕ := kernel_nat% (rowPack 1397)

/-- The stored number is `rowPack 1397`. -/
theorem entries1397_eq : rowPack 1397 = entries1397 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1398` of the mesh, as the kernel computes them. -/
noncomputable def entries1398 : ℕ := kernel_nat% (rowPack 1398)

/-- The stored number is `rowPack 1398`. -/
theorem entries1398_eq : rowPack 1398 = entries1398 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1399` of the mesh, as the kernel computes them. -/
noncomputable def entries1399 : ℕ := kernel_nat% (rowPack 1399)

/-- The stored number is `rowPack 1399`. -/
theorem entries1399_eq : rowPack 1399 = entries1399 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
