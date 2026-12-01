/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests141

/-!
# The rows 1200 to 1207 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1200` to `1207` of the mesh `β_j = j π / 2820`?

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

* `entries1200` to `entries1207` (one example, the November profile): the stored
  numbers.
* `entries1200_eq` to `entries1207_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1200` of the mesh, as the kernel computes them. -/
noncomputable def entries1200 : ℕ := kernel_nat% (rowPack 1200)

/-- The stored number is `rowPack 1200`. -/
theorem entries1200_eq : rowPack 1200 = entries1200 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1201` of the mesh, as the kernel computes them. -/
noncomputable def entries1201 : ℕ := kernel_nat% (rowPack 1201)

/-- The stored number is `rowPack 1201`. -/
theorem entries1201_eq : rowPack 1201 = entries1201 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1202` of the mesh, as the kernel computes them. -/
noncomputable def entries1202 : ℕ := kernel_nat% (rowPack 1202)

/-- The stored number is `rowPack 1202`. -/
theorem entries1202_eq : rowPack 1202 = entries1202 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1203` of the mesh, as the kernel computes them. -/
noncomputable def entries1203 : ℕ := kernel_nat% (rowPack 1203)

/-- The stored number is `rowPack 1203`. -/
theorem entries1203_eq : rowPack 1203 = entries1203 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1204` of the mesh, as the kernel computes them. -/
noncomputable def entries1204 : ℕ := kernel_nat% (rowPack 1204)

/-- The stored number is `rowPack 1204`. -/
theorem entries1204_eq : rowPack 1204 = entries1204 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1205` of the mesh, as the kernel computes them. -/
noncomputable def entries1205 : ℕ := kernel_nat% (rowPack 1205)

/-- The stored number is `rowPack 1205`. -/
theorem entries1205_eq : rowPack 1205 = entries1205 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1206` of the mesh, as the kernel computes them. -/
noncomputable def entries1206 : ℕ := kernel_nat% (rowPack 1206)

/-- The stored number is `rowPack 1206`. -/
theorem entries1206_eq : rowPack 1206 = entries1206 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1207` of the mesh, as the kernel computes them. -/
noncomputable def entries1207 : ℕ := kernel_nat% (rowPack 1207)

/-- The stored number is `rowPack 1207`. -/
theorem entries1207_eq : rowPack 1207 = entries1207 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
