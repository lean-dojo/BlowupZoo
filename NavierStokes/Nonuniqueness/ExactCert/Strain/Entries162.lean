/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests153

/-!
# The rows 1296 to 1303 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1296` to `1303` of the mesh `β_j = j π / 2820`?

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

* `entries1296` to `entries1303` (one example, the November profile): the stored
  numbers.
* `entries1296_eq` to `entries1303_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1296` of the mesh, as the kernel computes them. -/
noncomputable def entries1296 : ℕ := kernel_nat% (rowPack 1296)

/-- The stored number is `rowPack 1296`. -/
theorem entries1296_eq : rowPack 1296 = entries1296 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1297` of the mesh, as the kernel computes them. -/
noncomputable def entries1297 : ℕ := kernel_nat% (rowPack 1297)

/-- The stored number is `rowPack 1297`. -/
theorem entries1297_eq : rowPack 1297 = entries1297 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1298` of the mesh, as the kernel computes them. -/
noncomputable def entries1298 : ℕ := kernel_nat% (rowPack 1298)

/-- The stored number is `rowPack 1298`. -/
theorem entries1298_eq : rowPack 1298 = entries1298 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1299` of the mesh, as the kernel computes them. -/
noncomputable def entries1299 : ℕ := kernel_nat% (rowPack 1299)

/-- The stored number is `rowPack 1299`. -/
theorem entries1299_eq : rowPack 1299 = entries1299 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1300` of the mesh, as the kernel computes them. -/
noncomputable def entries1300 : ℕ := kernel_nat% (rowPack 1300)

/-- The stored number is `rowPack 1300`. -/
theorem entries1300_eq : rowPack 1300 = entries1300 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1301` of the mesh, as the kernel computes them. -/
noncomputable def entries1301 : ℕ := kernel_nat% (rowPack 1301)

/-- The stored number is `rowPack 1301`. -/
theorem entries1301_eq : rowPack 1301 = entries1301 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1302` of the mesh, as the kernel computes them. -/
noncomputable def entries1302 : ℕ := kernel_nat% (rowPack 1302)

/-- The stored number is `rowPack 1302`. -/
theorem entries1302_eq : rowPack 1302 = entries1302 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1303` of the mesh, as the kernel computes them. -/
noncomputable def entries1303 : ℕ := kernel_nat% (rowPack 1303)

/-- The stored number is `rowPack 1303`. -/
theorem entries1303_eq : rowPack 1303 = entries1303 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
