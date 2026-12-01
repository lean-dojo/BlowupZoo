/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests131

/-!
# The rows 1120 to 1127 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1120` to `1127` of the mesh `β_j = j π / 2820`?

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

* `entries1120` to `entries1127` (one example, the November profile): the stored
  numbers.
* `entries1120_eq` to `entries1127_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1120` of the mesh, as the kernel computes them. -/
noncomputable def entries1120 : ℕ := kernel_nat% (rowPack 1120)

/-- The stored number is `rowPack 1120`. -/
theorem entries1120_eq : rowPack 1120 = entries1120 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1121` of the mesh, as the kernel computes them. -/
noncomputable def entries1121 : ℕ := kernel_nat% (rowPack 1121)

/-- The stored number is `rowPack 1121`. -/
theorem entries1121_eq : rowPack 1121 = entries1121 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1122` of the mesh, as the kernel computes them. -/
noncomputable def entries1122 : ℕ := kernel_nat% (rowPack 1122)

/-- The stored number is `rowPack 1122`. -/
theorem entries1122_eq : rowPack 1122 = entries1122 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1123` of the mesh, as the kernel computes them. -/
noncomputable def entries1123 : ℕ := kernel_nat% (rowPack 1123)

/-- The stored number is `rowPack 1123`. -/
theorem entries1123_eq : rowPack 1123 = entries1123 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1124` of the mesh, as the kernel computes them. -/
noncomputable def entries1124 : ℕ := kernel_nat% (rowPack 1124)

/-- The stored number is `rowPack 1124`. -/
theorem entries1124_eq : rowPack 1124 = entries1124 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1125` of the mesh, as the kernel computes them. -/
noncomputable def entries1125 : ℕ := kernel_nat% (rowPack 1125)

/-- The stored number is `rowPack 1125`. -/
theorem entries1125_eq : rowPack 1125 = entries1125 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1126` of the mesh, as the kernel computes them. -/
noncomputable def entries1126 : ℕ := kernel_nat% (rowPack 1126)

/-- The stored number is `rowPack 1126`. -/
theorem entries1126_eq : rowPack 1126 = entries1126 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1127` of the mesh, as the kernel computes them. -/
noncomputable def entries1127 : ℕ := kernel_nat% (rowPack 1127)

/-- The stored number is `rowPack 1127`. -/
theorem entries1127_eq : rowPack 1127 = entries1127 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
