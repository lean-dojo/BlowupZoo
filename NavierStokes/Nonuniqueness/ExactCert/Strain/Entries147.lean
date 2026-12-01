/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests138

/-!
# The rows 1176 to 1183 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1176` to `1183` of the mesh `β_j = j π / 2820`?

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

* `entries1176` to `entries1183` (one example, the November profile): the stored
  numbers.
* `entries1176_eq` to `entries1183_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1176` of the mesh, as the kernel computes them. -/
noncomputable def entries1176 : ℕ := kernel_nat% (rowPack 1176)

/-- The stored number is `rowPack 1176`. -/
theorem entries1176_eq : rowPack 1176 = entries1176 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1177` of the mesh, as the kernel computes them. -/
noncomputable def entries1177 : ℕ := kernel_nat% (rowPack 1177)

/-- The stored number is `rowPack 1177`. -/
theorem entries1177_eq : rowPack 1177 = entries1177 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1178` of the mesh, as the kernel computes them. -/
noncomputable def entries1178 : ℕ := kernel_nat% (rowPack 1178)

/-- The stored number is `rowPack 1178`. -/
theorem entries1178_eq : rowPack 1178 = entries1178 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1179` of the mesh, as the kernel computes them. -/
noncomputable def entries1179 : ℕ := kernel_nat% (rowPack 1179)

/-- The stored number is `rowPack 1179`. -/
theorem entries1179_eq : rowPack 1179 = entries1179 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1180` of the mesh, as the kernel computes them. -/
noncomputable def entries1180 : ℕ := kernel_nat% (rowPack 1180)

/-- The stored number is `rowPack 1180`. -/
theorem entries1180_eq : rowPack 1180 = entries1180 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1181` of the mesh, as the kernel computes them. -/
noncomputable def entries1181 : ℕ := kernel_nat% (rowPack 1181)

/-- The stored number is `rowPack 1181`. -/
theorem entries1181_eq : rowPack 1181 = entries1181 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1182` of the mesh, as the kernel computes them. -/
noncomputable def entries1182 : ℕ := kernel_nat% (rowPack 1182)

/-- The stored number is `rowPack 1182`. -/
theorem entries1182_eq : rowPack 1182 = entries1182 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1183` of the mesh, as the kernel computes them. -/
noncomputable def entries1183 : ℕ := kernel_nat% (rowPack 1183)

/-- The stored number is `rowPack 1183`. -/
theorem entries1183_eq : rowPack 1183 = entries1183 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
