/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests139

/-!
# The rows 1184 to 1191 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1184` to `1191` of the mesh `β_j = j π / 2820`?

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

* `entries1184` to `entries1191` (one example, the November profile): the stored
  numbers.
* `entries1184_eq` to `entries1191_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1184` of the mesh, as the kernel computes them. -/
noncomputable def entries1184 : ℕ := kernel_nat% (rowPack 1184)

/-- The stored number is `rowPack 1184`. -/
theorem entries1184_eq : rowPack 1184 = entries1184 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1185` of the mesh, as the kernel computes them. -/
noncomputable def entries1185 : ℕ := kernel_nat% (rowPack 1185)

/-- The stored number is `rowPack 1185`. -/
theorem entries1185_eq : rowPack 1185 = entries1185 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1186` of the mesh, as the kernel computes them. -/
noncomputable def entries1186 : ℕ := kernel_nat% (rowPack 1186)

/-- The stored number is `rowPack 1186`. -/
theorem entries1186_eq : rowPack 1186 = entries1186 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1187` of the mesh, as the kernel computes them. -/
noncomputable def entries1187 : ℕ := kernel_nat% (rowPack 1187)

/-- The stored number is `rowPack 1187`. -/
theorem entries1187_eq : rowPack 1187 = entries1187 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1188` of the mesh, as the kernel computes them. -/
noncomputable def entries1188 : ℕ := kernel_nat% (rowPack 1188)

/-- The stored number is `rowPack 1188`. -/
theorem entries1188_eq : rowPack 1188 = entries1188 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1189` of the mesh, as the kernel computes them. -/
noncomputable def entries1189 : ℕ := kernel_nat% (rowPack 1189)

/-- The stored number is `rowPack 1189`. -/
theorem entries1189_eq : rowPack 1189 = entries1189 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1190` of the mesh, as the kernel computes them. -/
noncomputable def entries1190 : ℕ := kernel_nat% (rowPack 1190)

/-- The stored number is `rowPack 1190`. -/
theorem entries1190_eq : rowPack 1190 = entries1190 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1191` of the mesh, as the kernel computes them. -/
noncomputable def entries1191 : ℕ := kernel_nat% (rowPack 1191)

/-- The stored number is `rowPack 1191`. -/
theorem entries1191_eq : rowPack 1191 = entries1191 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
