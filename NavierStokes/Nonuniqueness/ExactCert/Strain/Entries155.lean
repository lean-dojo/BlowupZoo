/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests146

/-!
# The rows 1240 to 1247 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1240` to `1247` of the mesh `β_j = j π / 2820`?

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

* `entries1240` to `entries1247` (one example, the November profile): the stored
  numbers.
* `entries1240_eq` to `entries1247_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1240` of the mesh, as the kernel computes them. -/
noncomputable def entries1240 : ℕ := kernel_nat% (rowPack 1240)

/-- The stored number is `rowPack 1240`. -/
theorem entries1240_eq : rowPack 1240 = entries1240 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1241` of the mesh, as the kernel computes them. -/
noncomputable def entries1241 : ℕ := kernel_nat% (rowPack 1241)

/-- The stored number is `rowPack 1241`. -/
theorem entries1241_eq : rowPack 1241 = entries1241 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1242` of the mesh, as the kernel computes them. -/
noncomputable def entries1242 : ℕ := kernel_nat% (rowPack 1242)

/-- The stored number is `rowPack 1242`. -/
theorem entries1242_eq : rowPack 1242 = entries1242 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1243` of the mesh, as the kernel computes them. -/
noncomputable def entries1243 : ℕ := kernel_nat% (rowPack 1243)

/-- The stored number is `rowPack 1243`. -/
theorem entries1243_eq : rowPack 1243 = entries1243 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1244` of the mesh, as the kernel computes them. -/
noncomputable def entries1244 : ℕ := kernel_nat% (rowPack 1244)

/-- The stored number is `rowPack 1244`. -/
theorem entries1244_eq : rowPack 1244 = entries1244 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1245` of the mesh, as the kernel computes them. -/
noncomputable def entries1245 : ℕ := kernel_nat% (rowPack 1245)

/-- The stored number is `rowPack 1245`. -/
theorem entries1245_eq : rowPack 1245 = entries1245 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1246` of the mesh, as the kernel computes them. -/
noncomputable def entries1246 : ℕ := kernel_nat% (rowPack 1246)

/-- The stored number is `rowPack 1246`. -/
theorem entries1246_eq : rowPack 1246 = entries1246 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1247` of the mesh, as the kernel computes them. -/
noncomputable def entries1247 : ℕ := kernel_nat% (rowPack 1247)

/-- The stored number is `rowPack 1247`. -/
theorem entries1247_eq : rowPack 1247 = entries1247 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
