/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests136

/-!
# The rows 1160 to 1167 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1160` to `1167` of the mesh `β_j = j π / 2820`?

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

* `entries1160` to `entries1167` (one example, the November profile): the stored
  numbers.
* `entries1160_eq` to `entries1167_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1160` of the mesh, as the kernel computes them. -/
noncomputable def entries1160 : ℕ := kernel_nat% (rowPack 1160)

/-- The stored number is `rowPack 1160`. -/
theorem entries1160_eq : rowPack 1160 = entries1160 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1161` of the mesh, as the kernel computes them. -/
noncomputable def entries1161 : ℕ := kernel_nat% (rowPack 1161)

/-- The stored number is `rowPack 1161`. -/
theorem entries1161_eq : rowPack 1161 = entries1161 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1162` of the mesh, as the kernel computes them. -/
noncomputable def entries1162 : ℕ := kernel_nat% (rowPack 1162)

/-- The stored number is `rowPack 1162`. -/
theorem entries1162_eq : rowPack 1162 = entries1162 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1163` of the mesh, as the kernel computes them. -/
noncomputable def entries1163 : ℕ := kernel_nat% (rowPack 1163)

/-- The stored number is `rowPack 1163`. -/
theorem entries1163_eq : rowPack 1163 = entries1163 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1164` of the mesh, as the kernel computes them. -/
noncomputable def entries1164 : ℕ := kernel_nat% (rowPack 1164)

/-- The stored number is `rowPack 1164`. -/
theorem entries1164_eq : rowPack 1164 = entries1164 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1165` of the mesh, as the kernel computes them. -/
noncomputable def entries1165 : ℕ := kernel_nat% (rowPack 1165)

/-- The stored number is `rowPack 1165`. -/
theorem entries1165_eq : rowPack 1165 = entries1165 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1166` of the mesh, as the kernel computes them. -/
noncomputable def entries1166 : ℕ := kernel_nat% (rowPack 1166)

/-- The stored number is `rowPack 1166`. -/
theorem entries1166_eq : rowPack 1166 = entries1166 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1167` of the mesh, as the kernel computes them. -/
noncomputable def entries1167 : ℕ := kernel_nat% (rowPack 1167)

/-- The stored number is `rowPack 1167`. -/
theorem entries1167_eq : rowPack 1167 = entries1167 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
