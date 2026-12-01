/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests135

/-!
# The rows 1152 to 1159 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1152` to `1159` of the mesh `β_j = j π / 2820`?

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

* `entries1152` to `entries1159` (one example, the November profile): the stored
  numbers.
* `entries1152_eq` to `entries1159_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1152` of the mesh, as the kernel computes them. -/
noncomputable def entries1152 : ℕ := kernel_nat% (rowPack 1152)

/-- The stored number is `rowPack 1152`. -/
theorem entries1152_eq : rowPack 1152 = entries1152 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1153` of the mesh, as the kernel computes them. -/
noncomputable def entries1153 : ℕ := kernel_nat% (rowPack 1153)

/-- The stored number is `rowPack 1153`. -/
theorem entries1153_eq : rowPack 1153 = entries1153 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1154` of the mesh, as the kernel computes them. -/
noncomputable def entries1154 : ℕ := kernel_nat% (rowPack 1154)

/-- The stored number is `rowPack 1154`. -/
theorem entries1154_eq : rowPack 1154 = entries1154 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1155` of the mesh, as the kernel computes them. -/
noncomputable def entries1155 : ℕ := kernel_nat% (rowPack 1155)

/-- The stored number is `rowPack 1155`. -/
theorem entries1155_eq : rowPack 1155 = entries1155 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1156` of the mesh, as the kernel computes them. -/
noncomputable def entries1156 : ℕ := kernel_nat% (rowPack 1156)

/-- The stored number is `rowPack 1156`. -/
theorem entries1156_eq : rowPack 1156 = entries1156 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1157` of the mesh, as the kernel computes them. -/
noncomputable def entries1157 : ℕ := kernel_nat% (rowPack 1157)

/-- The stored number is `rowPack 1157`. -/
theorem entries1157_eq : rowPack 1157 = entries1157 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1158` of the mesh, as the kernel computes them. -/
noncomputable def entries1158 : ℕ := kernel_nat% (rowPack 1158)

/-- The stored number is `rowPack 1158`. -/
theorem entries1158_eq : rowPack 1158 = entries1158 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1159` of the mesh, as the kernel computes them. -/
noncomputable def entries1159 : ℕ := kernel_nat% (rowPack 1159)

/-- The stored number is `rowPack 1159`. -/
theorem entries1159_eq : rowPack 1159 = entries1159 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
