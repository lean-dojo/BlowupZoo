/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests127

/-!
# The rows 1088 to 1095 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1088` to `1095` of the mesh `β_j = j π / 2820`?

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

* `entries1088` to `entries1095` (one example, the November profile): the stored
  numbers.
* `entries1088_eq` to `entries1095_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1088` of the mesh, as the kernel computes them. -/
noncomputable def entries1088 : ℕ := kernel_nat% (rowPack 1088)

/-- The stored number is `rowPack 1088`. -/
theorem entries1088_eq : rowPack 1088 = entries1088 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1089` of the mesh, as the kernel computes them. -/
noncomputable def entries1089 : ℕ := kernel_nat% (rowPack 1089)

/-- The stored number is `rowPack 1089`. -/
theorem entries1089_eq : rowPack 1089 = entries1089 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1090` of the mesh, as the kernel computes them. -/
noncomputable def entries1090 : ℕ := kernel_nat% (rowPack 1090)

/-- The stored number is `rowPack 1090`. -/
theorem entries1090_eq : rowPack 1090 = entries1090 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1091` of the mesh, as the kernel computes them. -/
noncomputable def entries1091 : ℕ := kernel_nat% (rowPack 1091)

/-- The stored number is `rowPack 1091`. -/
theorem entries1091_eq : rowPack 1091 = entries1091 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1092` of the mesh, as the kernel computes them. -/
noncomputable def entries1092 : ℕ := kernel_nat% (rowPack 1092)

/-- The stored number is `rowPack 1092`. -/
theorem entries1092_eq : rowPack 1092 = entries1092 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1093` of the mesh, as the kernel computes them. -/
noncomputable def entries1093 : ℕ := kernel_nat% (rowPack 1093)

/-- The stored number is `rowPack 1093`. -/
theorem entries1093_eq : rowPack 1093 = entries1093 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1094` of the mesh, as the kernel computes them. -/
noncomputable def entries1094 : ℕ := kernel_nat% (rowPack 1094)

/-- The stored number is `rowPack 1094`. -/
theorem entries1094_eq : rowPack 1094 = entries1094 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1095` of the mesh, as the kernel computes them. -/
noncomputable def entries1095 : ℕ := kernel_nat% (rowPack 1095)

/-- The stored number is `rowPack 1095`. -/
theorem entries1095_eq : rowPack 1095 = entries1095 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
