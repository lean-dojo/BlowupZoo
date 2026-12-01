/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests148

/-!
# The rows 1256 to 1263 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1256` to `1263` of the mesh `β_j = j π / 2820`?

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

* `entries1256` to `entries1263` (one example, the November profile): the stored
  numbers.
* `entries1256_eq` to `entries1263_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1256` of the mesh, as the kernel computes them. -/
noncomputable def entries1256 : ℕ := kernel_nat% (rowPack 1256)

/-- The stored number is `rowPack 1256`. -/
theorem entries1256_eq : rowPack 1256 = entries1256 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1257` of the mesh, as the kernel computes them. -/
noncomputable def entries1257 : ℕ := kernel_nat% (rowPack 1257)

/-- The stored number is `rowPack 1257`. -/
theorem entries1257_eq : rowPack 1257 = entries1257 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1258` of the mesh, as the kernel computes them. -/
noncomputable def entries1258 : ℕ := kernel_nat% (rowPack 1258)

/-- The stored number is `rowPack 1258`. -/
theorem entries1258_eq : rowPack 1258 = entries1258 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1259` of the mesh, as the kernel computes them. -/
noncomputable def entries1259 : ℕ := kernel_nat% (rowPack 1259)

/-- The stored number is `rowPack 1259`. -/
theorem entries1259_eq : rowPack 1259 = entries1259 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1260` of the mesh, as the kernel computes them. -/
noncomputable def entries1260 : ℕ := kernel_nat% (rowPack 1260)

/-- The stored number is `rowPack 1260`. -/
theorem entries1260_eq : rowPack 1260 = entries1260 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1261` of the mesh, as the kernel computes them. -/
noncomputable def entries1261 : ℕ := kernel_nat% (rowPack 1261)

/-- The stored number is `rowPack 1261`. -/
theorem entries1261_eq : rowPack 1261 = entries1261 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1262` of the mesh, as the kernel computes them. -/
noncomputable def entries1262 : ℕ := kernel_nat% (rowPack 1262)

/-- The stored number is `rowPack 1262`. -/
theorem entries1262_eq : rowPack 1262 = entries1262 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1263` of the mesh, as the kernel computes them. -/
noncomputable def entries1263 : ℕ := kernel_nat% (rowPack 1263)

/-- The stored number is `rowPack 1263`. -/
theorem entries1263_eq : rowPack 1263 = entries1263 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
