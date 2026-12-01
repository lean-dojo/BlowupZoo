/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests133

/-!
# The rows 1136 to 1143 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1136` to `1143` of the mesh `β_j = j π / 2820`?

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

* `entries1136` to `entries1143` (one example, the November profile): the stored
  numbers.
* `entries1136_eq` to `entries1143_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1136` of the mesh, as the kernel computes them. -/
noncomputable def entries1136 : ℕ := kernel_nat% (rowPack 1136)

/-- The stored number is `rowPack 1136`. -/
theorem entries1136_eq : rowPack 1136 = entries1136 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1137` of the mesh, as the kernel computes them. -/
noncomputable def entries1137 : ℕ := kernel_nat% (rowPack 1137)

/-- The stored number is `rowPack 1137`. -/
theorem entries1137_eq : rowPack 1137 = entries1137 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1138` of the mesh, as the kernel computes them. -/
noncomputable def entries1138 : ℕ := kernel_nat% (rowPack 1138)

/-- The stored number is `rowPack 1138`. -/
theorem entries1138_eq : rowPack 1138 = entries1138 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1139` of the mesh, as the kernel computes them. -/
noncomputable def entries1139 : ℕ := kernel_nat% (rowPack 1139)

/-- The stored number is `rowPack 1139`. -/
theorem entries1139_eq : rowPack 1139 = entries1139 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1140` of the mesh, as the kernel computes them. -/
noncomputable def entries1140 : ℕ := kernel_nat% (rowPack 1140)

/-- The stored number is `rowPack 1140`. -/
theorem entries1140_eq : rowPack 1140 = entries1140 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1141` of the mesh, as the kernel computes them. -/
noncomputable def entries1141 : ℕ := kernel_nat% (rowPack 1141)

/-- The stored number is `rowPack 1141`. -/
theorem entries1141_eq : rowPack 1141 = entries1141 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1142` of the mesh, as the kernel computes them. -/
noncomputable def entries1142 : ℕ := kernel_nat% (rowPack 1142)

/-- The stored number is `rowPack 1142`. -/
theorem entries1142_eq : rowPack 1142 = entries1142 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1143` of the mesh, as the kernel computes them. -/
noncomputable def entries1143 : ℕ := kernel_nat% (rowPack 1143)

/-- The stored number is `rowPack 1143`. -/
theorem entries1143_eq : rowPack 1143 = entries1143 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
