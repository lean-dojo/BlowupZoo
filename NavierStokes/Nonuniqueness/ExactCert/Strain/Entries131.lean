/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests122

/-!
# The rows 1048 to 1055 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1048` to `1055` of the mesh `β_j = j π / 2820`?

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

* `entries1048` to `entries1055` (one example, the November profile): the stored
  numbers.
* `entries1048_eq` to `entries1055_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1048` of the mesh, as the kernel computes them. -/
noncomputable def entries1048 : ℕ := kernel_nat% (rowPack 1048)

/-- The stored number is `rowPack 1048`. -/
theorem entries1048_eq : rowPack 1048 = entries1048 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1049` of the mesh, as the kernel computes them. -/
noncomputable def entries1049 : ℕ := kernel_nat% (rowPack 1049)

/-- The stored number is `rowPack 1049`. -/
theorem entries1049_eq : rowPack 1049 = entries1049 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1050` of the mesh, as the kernel computes them. -/
noncomputable def entries1050 : ℕ := kernel_nat% (rowPack 1050)

/-- The stored number is `rowPack 1050`. -/
theorem entries1050_eq : rowPack 1050 = entries1050 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1051` of the mesh, as the kernel computes them. -/
noncomputable def entries1051 : ℕ := kernel_nat% (rowPack 1051)

/-- The stored number is `rowPack 1051`. -/
theorem entries1051_eq : rowPack 1051 = entries1051 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1052` of the mesh, as the kernel computes them. -/
noncomputable def entries1052 : ℕ := kernel_nat% (rowPack 1052)

/-- The stored number is `rowPack 1052`. -/
theorem entries1052_eq : rowPack 1052 = entries1052 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1053` of the mesh, as the kernel computes them. -/
noncomputable def entries1053 : ℕ := kernel_nat% (rowPack 1053)

/-- The stored number is `rowPack 1053`. -/
theorem entries1053_eq : rowPack 1053 = entries1053 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1054` of the mesh, as the kernel computes them. -/
noncomputable def entries1054 : ℕ := kernel_nat% (rowPack 1054)

/-- The stored number is `rowPack 1054`. -/
theorem entries1054_eq : rowPack 1054 = entries1054 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1055` of the mesh, as the kernel computes them. -/
noncomputable def entries1055 : ℕ := kernel_nat% (rowPack 1055)

/-- The stored number is `rowPack 1055`. -/
theorem entries1055_eq : rowPack 1055 = entries1055 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
