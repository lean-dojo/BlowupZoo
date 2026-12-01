/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests130

/-!
# The rows 1112 to 1119 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1112` to `1119` of the mesh `β_j = j π / 2820`?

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

* `entries1112` to `entries1119` (one example, the November profile): the stored
  numbers.
* `entries1112_eq` to `entries1119_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1112` of the mesh, as the kernel computes them. -/
noncomputable def entries1112 : ℕ := kernel_nat% (rowPack 1112)

/-- The stored number is `rowPack 1112`. -/
theorem entries1112_eq : rowPack 1112 = entries1112 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1113` of the mesh, as the kernel computes them. -/
noncomputable def entries1113 : ℕ := kernel_nat% (rowPack 1113)

/-- The stored number is `rowPack 1113`. -/
theorem entries1113_eq : rowPack 1113 = entries1113 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1114` of the mesh, as the kernel computes them. -/
noncomputable def entries1114 : ℕ := kernel_nat% (rowPack 1114)

/-- The stored number is `rowPack 1114`. -/
theorem entries1114_eq : rowPack 1114 = entries1114 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1115` of the mesh, as the kernel computes them. -/
noncomputable def entries1115 : ℕ := kernel_nat% (rowPack 1115)

/-- The stored number is `rowPack 1115`. -/
theorem entries1115_eq : rowPack 1115 = entries1115 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1116` of the mesh, as the kernel computes them. -/
noncomputable def entries1116 : ℕ := kernel_nat% (rowPack 1116)

/-- The stored number is `rowPack 1116`. -/
theorem entries1116_eq : rowPack 1116 = entries1116 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1117` of the mesh, as the kernel computes them. -/
noncomputable def entries1117 : ℕ := kernel_nat% (rowPack 1117)

/-- The stored number is `rowPack 1117`. -/
theorem entries1117_eq : rowPack 1117 = entries1117 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1118` of the mesh, as the kernel computes them. -/
noncomputable def entries1118 : ℕ := kernel_nat% (rowPack 1118)

/-- The stored number is `rowPack 1118`. -/
theorem entries1118_eq : rowPack 1118 = entries1118 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1119` of the mesh, as the kernel computes them. -/
noncomputable def entries1119 : ℕ := kernel_nat% (rowPack 1119)

/-- The stored number is `rowPack 1119`. -/
theorem entries1119_eq : rowPack 1119 = entries1119 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
