/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests134

/-!
# The rows 1144 to 1151 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1144` to `1151` of the mesh `β_j = j π / 2820`?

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

* `entries1144` to `entries1151` (one example, the November profile): the stored
  numbers.
* `entries1144_eq` to `entries1151_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1144` of the mesh, as the kernel computes them. -/
noncomputable def entries1144 : ℕ := kernel_nat% (rowPack 1144)

/-- The stored number is `rowPack 1144`. -/
theorem entries1144_eq : rowPack 1144 = entries1144 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1145` of the mesh, as the kernel computes them. -/
noncomputable def entries1145 : ℕ := kernel_nat% (rowPack 1145)

/-- The stored number is `rowPack 1145`. -/
theorem entries1145_eq : rowPack 1145 = entries1145 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1146` of the mesh, as the kernel computes them. -/
noncomputable def entries1146 : ℕ := kernel_nat% (rowPack 1146)

/-- The stored number is `rowPack 1146`. -/
theorem entries1146_eq : rowPack 1146 = entries1146 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1147` of the mesh, as the kernel computes them. -/
noncomputable def entries1147 : ℕ := kernel_nat% (rowPack 1147)

/-- The stored number is `rowPack 1147`. -/
theorem entries1147_eq : rowPack 1147 = entries1147 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1148` of the mesh, as the kernel computes them. -/
noncomputable def entries1148 : ℕ := kernel_nat% (rowPack 1148)

/-- The stored number is `rowPack 1148`. -/
theorem entries1148_eq : rowPack 1148 = entries1148 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1149` of the mesh, as the kernel computes them. -/
noncomputable def entries1149 : ℕ := kernel_nat% (rowPack 1149)

/-- The stored number is `rowPack 1149`. -/
theorem entries1149_eq : rowPack 1149 = entries1149 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1150` of the mesh, as the kernel computes them. -/
noncomputable def entries1150 : ℕ := kernel_nat% (rowPack 1150)

/-- The stored number is `rowPack 1150`. -/
theorem entries1150_eq : rowPack 1150 = entries1150 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1151` of the mesh, as the kernel computes them. -/
noncomputable def entries1151 : ℕ := kernel_nat% (rowPack 1151)

/-- The stored number is `rowPack 1151`. -/
theorem entries1151_eq : rowPack 1151 = entries1151 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
