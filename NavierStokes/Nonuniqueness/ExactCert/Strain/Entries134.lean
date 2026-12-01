/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests125

/-!
# The rows 1072 to 1079 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1072` to `1079` of the mesh `β_j = j π / 2820`?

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

* `entries1072` to `entries1079` (one example, the November profile): the stored
  numbers.
* `entries1072_eq` to `entries1079_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1072` of the mesh, as the kernel computes them. -/
noncomputable def entries1072 : ℕ := kernel_nat% (rowPack 1072)

/-- The stored number is `rowPack 1072`. -/
theorem entries1072_eq : rowPack 1072 = entries1072 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1073` of the mesh, as the kernel computes them. -/
noncomputable def entries1073 : ℕ := kernel_nat% (rowPack 1073)

/-- The stored number is `rowPack 1073`. -/
theorem entries1073_eq : rowPack 1073 = entries1073 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1074` of the mesh, as the kernel computes them. -/
noncomputable def entries1074 : ℕ := kernel_nat% (rowPack 1074)

/-- The stored number is `rowPack 1074`. -/
theorem entries1074_eq : rowPack 1074 = entries1074 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1075` of the mesh, as the kernel computes them. -/
noncomputable def entries1075 : ℕ := kernel_nat% (rowPack 1075)

/-- The stored number is `rowPack 1075`. -/
theorem entries1075_eq : rowPack 1075 = entries1075 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1076` of the mesh, as the kernel computes them. -/
noncomputable def entries1076 : ℕ := kernel_nat% (rowPack 1076)

/-- The stored number is `rowPack 1076`. -/
theorem entries1076_eq : rowPack 1076 = entries1076 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1077` of the mesh, as the kernel computes them. -/
noncomputable def entries1077 : ℕ := kernel_nat% (rowPack 1077)

/-- The stored number is `rowPack 1077`. -/
theorem entries1077_eq : rowPack 1077 = entries1077 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1078` of the mesh, as the kernel computes them. -/
noncomputable def entries1078 : ℕ := kernel_nat% (rowPack 1078)

/-- The stored number is `rowPack 1078`. -/
theorem entries1078_eq : rowPack 1078 = entries1078 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1079` of the mesh, as the kernel computes them. -/
noncomputable def entries1079 : ℕ := kernel_nat% (rowPack 1079)

/-- The stored number is `rowPack 1079`. -/
theorem entries1079_eq : rowPack 1079 = entries1079 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
