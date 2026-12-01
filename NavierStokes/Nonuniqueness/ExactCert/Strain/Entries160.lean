/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests151

/-!
# The rows 1280 to 1287 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1280` to `1287` of the mesh `β_j = j π / 2820`?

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

* `entries1280` to `entries1287` (one example, the November profile): the stored
  numbers.
* `entries1280_eq` to `entries1287_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1280` of the mesh, as the kernel computes them. -/
noncomputable def entries1280 : ℕ := kernel_nat% (rowPack 1280)

/-- The stored number is `rowPack 1280`. -/
theorem entries1280_eq : rowPack 1280 = entries1280 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1281` of the mesh, as the kernel computes them. -/
noncomputable def entries1281 : ℕ := kernel_nat% (rowPack 1281)

/-- The stored number is `rowPack 1281`. -/
theorem entries1281_eq : rowPack 1281 = entries1281 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1282` of the mesh, as the kernel computes them. -/
noncomputable def entries1282 : ℕ := kernel_nat% (rowPack 1282)

/-- The stored number is `rowPack 1282`. -/
theorem entries1282_eq : rowPack 1282 = entries1282 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1283` of the mesh, as the kernel computes them. -/
noncomputable def entries1283 : ℕ := kernel_nat% (rowPack 1283)

/-- The stored number is `rowPack 1283`. -/
theorem entries1283_eq : rowPack 1283 = entries1283 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1284` of the mesh, as the kernel computes them. -/
noncomputable def entries1284 : ℕ := kernel_nat% (rowPack 1284)

/-- The stored number is `rowPack 1284`. -/
theorem entries1284_eq : rowPack 1284 = entries1284 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1285` of the mesh, as the kernel computes them. -/
noncomputable def entries1285 : ℕ := kernel_nat% (rowPack 1285)

/-- The stored number is `rowPack 1285`. -/
theorem entries1285_eq : rowPack 1285 = entries1285 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1286` of the mesh, as the kernel computes them. -/
noncomputable def entries1286 : ℕ := kernel_nat% (rowPack 1286)

/-- The stored number is `rowPack 1286`. -/
theorem entries1286_eq : rowPack 1286 = entries1286 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1287` of the mesh, as the kernel computes them. -/
noncomputable def entries1287 : ℕ := kernel_nat% (rowPack 1287)

/-- The stored number is `rowPack 1287`. -/
theorem entries1287_eq : rowPack 1287 = entries1287 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
