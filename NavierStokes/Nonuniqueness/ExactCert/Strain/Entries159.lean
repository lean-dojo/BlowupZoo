/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests150

/-!
# The rows 1272 to 1279 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1272` to `1279` of the mesh `β_j = j π / 2820`?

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

* `entries1272` to `entries1279` (one example, the November profile): the stored
  numbers.
* `entries1272_eq` to `entries1279_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1272` of the mesh, as the kernel computes them. -/
noncomputable def entries1272 : ℕ := kernel_nat% (rowPack 1272)

/-- The stored number is `rowPack 1272`. -/
theorem entries1272_eq : rowPack 1272 = entries1272 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1273` of the mesh, as the kernel computes them. -/
noncomputable def entries1273 : ℕ := kernel_nat% (rowPack 1273)

/-- The stored number is `rowPack 1273`. -/
theorem entries1273_eq : rowPack 1273 = entries1273 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1274` of the mesh, as the kernel computes them. -/
noncomputable def entries1274 : ℕ := kernel_nat% (rowPack 1274)

/-- The stored number is `rowPack 1274`. -/
theorem entries1274_eq : rowPack 1274 = entries1274 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1275` of the mesh, as the kernel computes them. -/
noncomputable def entries1275 : ℕ := kernel_nat% (rowPack 1275)

/-- The stored number is `rowPack 1275`. -/
theorem entries1275_eq : rowPack 1275 = entries1275 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1276` of the mesh, as the kernel computes them. -/
noncomputable def entries1276 : ℕ := kernel_nat% (rowPack 1276)

/-- The stored number is `rowPack 1276`. -/
theorem entries1276_eq : rowPack 1276 = entries1276 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1277` of the mesh, as the kernel computes them. -/
noncomputable def entries1277 : ℕ := kernel_nat% (rowPack 1277)

/-- The stored number is `rowPack 1277`. -/
theorem entries1277_eq : rowPack 1277 = entries1277 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1278` of the mesh, as the kernel computes them. -/
noncomputable def entries1278 : ℕ := kernel_nat% (rowPack 1278)

/-- The stored number is `rowPack 1278`. -/
theorem entries1278_eq : rowPack 1278 = entries1278 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1279` of the mesh, as the kernel computes them. -/
noncomputable def entries1279 : ℕ := kernel_nat% (rowPack 1279)

/-- The stored number is `rowPack 1279`. -/
theorem entries1279_eq : rowPack 1279 = entries1279 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
