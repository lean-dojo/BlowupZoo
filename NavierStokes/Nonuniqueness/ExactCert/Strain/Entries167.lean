/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests158

/-!
# The rows 1336 to 1343 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1336` to `1343` of the mesh `β_j = j π / 2820`?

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

* `entries1336` to `entries1343` (one example, the November profile): the stored
  numbers.
* `entries1336_eq` to `entries1343_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1336` of the mesh, as the kernel computes them. -/
noncomputable def entries1336 : ℕ := kernel_nat% (rowPack 1336)

/-- The stored number is `rowPack 1336`. -/
theorem entries1336_eq : rowPack 1336 = entries1336 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1337` of the mesh, as the kernel computes them. -/
noncomputable def entries1337 : ℕ := kernel_nat% (rowPack 1337)

/-- The stored number is `rowPack 1337`. -/
theorem entries1337_eq : rowPack 1337 = entries1337 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1338` of the mesh, as the kernel computes them. -/
noncomputable def entries1338 : ℕ := kernel_nat% (rowPack 1338)

/-- The stored number is `rowPack 1338`. -/
theorem entries1338_eq : rowPack 1338 = entries1338 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1339` of the mesh, as the kernel computes them. -/
noncomputable def entries1339 : ℕ := kernel_nat% (rowPack 1339)

/-- The stored number is `rowPack 1339`. -/
theorem entries1339_eq : rowPack 1339 = entries1339 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1340` of the mesh, as the kernel computes them. -/
noncomputable def entries1340 : ℕ := kernel_nat% (rowPack 1340)

/-- The stored number is `rowPack 1340`. -/
theorem entries1340_eq : rowPack 1340 = entries1340 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1341` of the mesh, as the kernel computes them. -/
noncomputable def entries1341 : ℕ := kernel_nat% (rowPack 1341)

/-- The stored number is `rowPack 1341`. -/
theorem entries1341_eq : rowPack 1341 = entries1341 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1342` of the mesh, as the kernel computes them. -/
noncomputable def entries1342 : ℕ := kernel_nat% (rowPack 1342)

/-- The stored number is `rowPack 1342`. -/
theorem entries1342_eq : rowPack 1342 = entries1342 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1343` of the mesh, as the kernel computes them. -/
noncomputable def entries1343 : ℕ := kernel_nat% (rowPack 1343)

/-- The stored number is `rowPack 1343`. -/
theorem entries1343_eq : rowPack 1343 = entries1343 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
