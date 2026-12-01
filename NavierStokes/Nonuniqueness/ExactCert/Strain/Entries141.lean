/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests132

/-!
# The rows 1128 to 1135 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1128` to `1135` of the mesh `β_j = j π / 2820`?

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

* `entries1128` to `entries1135` (one example, the November profile): the stored
  numbers.
* `entries1128_eq` to `entries1135_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1128` of the mesh, as the kernel computes them. -/
noncomputable def entries1128 : ℕ := kernel_nat% (rowPack 1128)

/-- The stored number is `rowPack 1128`. -/
theorem entries1128_eq : rowPack 1128 = entries1128 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1129` of the mesh, as the kernel computes them. -/
noncomputable def entries1129 : ℕ := kernel_nat% (rowPack 1129)

/-- The stored number is `rowPack 1129`. -/
theorem entries1129_eq : rowPack 1129 = entries1129 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1130` of the mesh, as the kernel computes them. -/
noncomputable def entries1130 : ℕ := kernel_nat% (rowPack 1130)

/-- The stored number is `rowPack 1130`. -/
theorem entries1130_eq : rowPack 1130 = entries1130 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1131` of the mesh, as the kernel computes them. -/
noncomputable def entries1131 : ℕ := kernel_nat% (rowPack 1131)

/-- The stored number is `rowPack 1131`. -/
theorem entries1131_eq : rowPack 1131 = entries1131 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1132` of the mesh, as the kernel computes them. -/
noncomputable def entries1132 : ℕ := kernel_nat% (rowPack 1132)

/-- The stored number is `rowPack 1132`. -/
theorem entries1132_eq : rowPack 1132 = entries1132 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1133` of the mesh, as the kernel computes them. -/
noncomputable def entries1133 : ℕ := kernel_nat% (rowPack 1133)

/-- The stored number is `rowPack 1133`. -/
theorem entries1133_eq : rowPack 1133 = entries1133 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1134` of the mesh, as the kernel computes them. -/
noncomputable def entries1134 : ℕ := kernel_nat% (rowPack 1134)

/-- The stored number is `rowPack 1134`. -/
theorem entries1134_eq : rowPack 1134 = entries1134 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1135` of the mesh, as the kernel computes them. -/
noncomputable def entries1135 : ℕ := kernel_nat% (rowPack 1135)

/-- The stored number is `rowPack 1135`. -/
theorem entries1135_eq : rowPack 1135 = entries1135 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
