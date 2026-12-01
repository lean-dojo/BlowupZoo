/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests166

/-!
# The rows 1400 to 1407 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1400` to `1407` of the mesh `β_j = j π / 2820`?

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

* `entries1400` to `entries1407` (one example, the November profile): the stored
  numbers.
* `entries1400_eq` to `entries1407_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1400` of the mesh, as the kernel computes them. -/
noncomputable def entries1400 : ℕ := kernel_nat% (rowPack 1400)

/-- The stored number is `rowPack 1400`. -/
theorem entries1400_eq : rowPack 1400 = entries1400 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1401` of the mesh, as the kernel computes them. -/
noncomputable def entries1401 : ℕ := kernel_nat% (rowPack 1401)

/-- The stored number is `rowPack 1401`. -/
theorem entries1401_eq : rowPack 1401 = entries1401 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1402` of the mesh, as the kernel computes them. -/
noncomputable def entries1402 : ℕ := kernel_nat% (rowPack 1402)

/-- The stored number is `rowPack 1402`. -/
theorem entries1402_eq : rowPack 1402 = entries1402 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1403` of the mesh, as the kernel computes them. -/
noncomputable def entries1403 : ℕ := kernel_nat% (rowPack 1403)

/-- The stored number is `rowPack 1403`. -/
theorem entries1403_eq : rowPack 1403 = entries1403 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1404` of the mesh, as the kernel computes them. -/
noncomputable def entries1404 : ℕ := kernel_nat% (rowPack 1404)

/-- The stored number is `rowPack 1404`. -/
theorem entries1404_eq : rowPack 1404 = entries1404 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1405` of the mesh, as the kernel computes them. -/
noncomputable def entries1405 : ℕ := kernel_nat% (rowPack 1405)

/-- The stored number is `rowPack 1405`. -/
theorem entries1405_eq : rowPack 1405 = entries1405 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1406` of the mesh, as the kernel computes them. -/
noncomputable def entries1406 : ℕ := kernel_nat% (rowPack 1406)

/-- The stored number is `rowPack 1406`. -/
theorem entries1406_eq : rowPack 1406 = entries1406 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1407` of the mesh, as the kernel computes them. -/
noncomputable def entries1407 : ℕ := kernel_nat% (rowPack 1407)

/-- The stored number is `rowPack 1407`. -/
theorem entries1407_eq : rowPack 1407 = entries1407 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
