/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests123

/-!
# The rows 1056 to 1063 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1056` to `1063` of the mesh `β_j = j π / 2820`?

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

* `entries1056` to `entries1063` (one example, the November profile): the stored
  numbers.
* `entries1056_eq` to `entries1063_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1056` of the mesh, as the kernel computes them. -/
noncomputable def entries1056 : ℕ := kernel_nat% (rowPack 1056)

/-- The stored number is `rowPack 1056`. -/
theorem entries1056_eq : rowPack 1056 = entries1056 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1057` of the mesh, as the kernel computes them. -/
noncomputable def entries1057 : ℕ := kernel_nat% (rowPack 1057)

/-- The stored number is `rowPack 1057`. -/
theorem entries1057_eq : rowPack 1057 = entries1057 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1058` of the mesh, as the kernel computes them. -/
noncomputable def entries1058 : ℕ := kernel_nat% (rowPack 1058)

/-- The stored number is `rowPack 1058`. -/
theorem entries1058_eq : rowPack 1058 = entries1058 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1059` of the mesh, as the kernel computes them. -/
noncomputable def entries1059 : ℕ := kernel_nat% (rowPack 1059)

/-- The stored number is `rowPack 1059`. -/
theorem entries1059_eq : rowPack 1059 = entries1059 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1060` of the mesh, as the kernel computes them. -/
noncomputable def entries1060 : ℕ := kernel_nat% (rowPack 1060)

/-- The stored number is `rowPack 1060`. -/
theorem entries1060_eq : rowPack 1060 = entries1060 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1061` of the mesh, as the kernel computes them. -/
noncomputable def entries1061 : ℕ := kernel_nat% (rowPack 1061)

/-- The stored number is `rowPack 1061`. -/
theorem entries1061_eq : rowPack 1061 = entries1061 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1062` of the mesh, as the kernel computes them. -/
noncomputable def entries1062 : ℕ := kernel_nat% (rowPack 1062)

/-- The stored number is `rowPack 1062`. -/
theorem entries1062_eq : rowPack 1062 = entries1062 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1063` of the mesh, as the kernel computes them. -/
noncomputable def entries1063 : ℕ := kernel_nat% (rowPack 1063)

/-- The stored number is `rowPack 1063`. -/
theorem entries1063_eq : rowPack 1063 = entries1063 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
