/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests140

/-!
# The rows 1192 to 1199 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1192` to `1199` of the mesh `β_j = j π / 2820`?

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

* `entries1192` to `entries1199` (one example, the November profile): the stored
  numbers.
* `entries1192_eq` to `entries1199_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1192` of the mesh, as the kernel computes them. -/
noncomputable def entries1192 : ℕ := kernel_nat% (rowPack 1192)

/-- The stored number is `rowPack 1192`. -/
theorem entries1192_eq : rowPack 1192 = entries1192 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1193` of the mesh, as the kernel computes them. -/
noncomputable def entries1193 : ℕ := kernel_nat% (rowPack 1193)

/-- The stored number is `rowPack 1193`. -/
theorem entries1193_eq : rowPack 1193 = entries1193 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1194` of the mesh, as the kernel computes them. -/
noncomputable def entries1194 : ℕ := kernel_nat% (rowPack 1194)

/-- The stored number is `rowPack 1194`. -/
theorem entries1194_eq : rowPack 1194 = entries1194 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1195` of the mesh, as the kernel computes them. -/
noncomputable def entries1195 : ℕ := kernel_nat% (rowPack 1195)

/-- The stored number is `rowPack 1195`. -/
theorem entries1195_eq : rowPack 1195 = entries1195 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1196` of the mesh, as the kernel computes them. -/
noncomputable def entries1196 : ℕ := kernel_nat% (rowPack 1196)

/-- The stored number is `rowPack 1196`. -/
theorem entries1196_eq : rowPack 1196 = entries1196 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1197` of the mesh, as the kernel computes them. -/
noncomputable def entries1197 : ℕ := kernel_nat% (rowPack 1197)

/-- The stored number is `rowPack 1197`. -/
theorem entries1197_eq : rowPack 1197 = entries1197 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1198` of the mesh, as the kernel computes them. -/
noncomputable def entries1198 : ℕ := kernel_nat% (rowPack 1198)

/-- The stored number is `rowPack 1198`. -/
theorem entries1198_eq : rowPack 1198 = entries1198 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1199` of the mesh, as the kernel computes them. -/
noncomputable def entries1199 : ℕ := kernel_nat% (rowPack 1199)

/-- The stored number is `rowPack 1199`. -/
theorem entries1199_eq : rowPack 1199 = entries1199 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
