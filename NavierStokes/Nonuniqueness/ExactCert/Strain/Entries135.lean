/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests126

/-!
# The rows 1080 to 1087 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1080` to `1087` of the mesh `β_j = j π / 2820`?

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

* `entries1080` to `entries1087` (one example, the November profile): the stored
  numbers.
* `entries1080_eq` to `entries1087_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1080` of the mesh, as the kernel computes them. -/
noncomputable def entries1080 : ℕ := kernel_nat% (rowPack 1080)

/-- The stored number is `rowPack 1080`. -/
theorem entries1080_eq : rowPack 1080 = entries1080 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1081` of the mesh, as the kernel computes them. -/
noncomputable def entries1081 : ℕ := kernel_nat% (rowPack 1081)

/-- The stored number is `rowPack 1081`. -/
theorem entries1081_eq : rowPack 1081 = entries1081 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1082` of the mesh, as the kernel computes them. -/
noncomputable def entries1082 : ℕ := kernel_nat% (rowPack 1082)

/-- The stored number is `rowPack 1082`. -/
theorem entries1082_eq : rowPack 1082 = entries1082 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1083` of the mesh, as the kernel computes them. -/
noncomputable def entries1083 : ℕ := kernel_nat% (rowPack 1083)

/-- The stored number is `rowPack 1083`. -/
theorem entries1083_eq : rowPack 1083 = entries1083 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1084` of the mesh, as the kernel computes them. -/
noncomputable def entries1084 : ℕ := kernel_nat% (rowPack 1084)

/-- The stored number is `rowPack 1084`. -/
theorem entries1084_eq : rowPack 1084 = entries1084 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1085` of the mesh, as the kernel computes them. -/
noncomputable def entries1085 : ℕ := kernel_nat% (rowPack 1085)

/-- The stored number is `rowPack 1085`. -/
theorem entries1085_eq : rowPack 1085 = entries1085 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1086` of the mesh, as the kernel computes them. -/
noncomputable def entries1086 : ℕ := kernel_nat% (rowPack 1086)

/-- The stored number is `rowPack 1086`. -/
theorem entries1086_eq : rowPack 1086 = entries1086 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1087` of the mesh, as the kernel computes them. -/
noncomputable def entries1087 : ℕ := kernel_nat% (rowPack 1087)

/-- The stored number is `rowPack 1087`. -/
theorem entries1087_eq : rowPack 1087 = entries1087 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
