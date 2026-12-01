/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests162

/-!
# The rows 1368 to 1375 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1368` to `1375` of the mesh `β_j = j π / 2820`?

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

* `entries1368` to `entries1375` (one example, the November profile): the stored
  numbers.
* `entries1368_eq` to `entries1375_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1368` of the mesh, as the kernel computes them. -/
noncomputable def entries1368 : ℕ := kernel_nat% (rowPack 1368)

/-- The stored number is `rowPack 1368`. -/
theorem entries1368_eq : rowPack 1368 = entries1368 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1369` of the mesh, as the kernel computes them. -/
noncomputable def entries1369 : ℕ := kernel_nat% (rowPack 1369)

/-- The stored number is `rowPack 1369`. -/
theorem entries1369_eq : rowPack 1369 = entries1369 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1370` of the mesh, as the kernel computes them. -/
noncomputable def entries1370 : ℕ := kernel_nat% (rowPack 1370)

/-- The stored number is `rowPack 1370`. -/
theorem entries1370_eq : rowPack 1370 = entries1370 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1371` of the mesh, as the kernel computes them. -/
noncomputable def entries1371 : ℕ := kernel_nat% (rowPack 1371)

/-- The stored number is `rowPack 1371`. -/
theorem entries1371_eq : rowPack 1371 = entries1371 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1372` of the mesh, as the kernel computes them. -/
noncomputable def entries1372 : ℕ := kernel_nat% (rowPack 1372)

/-- The stored number is `rowPack 1372`. -/
theorem entries1372_eq : rowPack 1372 = entries1372 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1373` of the mesh, as the kernel computes them. -/
noncomputable def entries1373 : ℕ := kernel_nat% (rowPack 1373)

/-- The stored number is `rowPack 1373`. -/
theorem entries1373_eq : rowPack 1373 = entries1373 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1374` of the mesh, as the kernel computes them. -/
noncomputable def entries1374 : ℕ := kernel_nat% (rowPack 1374)

/-- The stored number is `rowPack 1374`. -/
theorem entries1374_eq : rowPack 1374 = entries1374 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1375` of the mesh, as the kernel computes them. -/
noncomputable def entries1375 : ℕ := kernel_nat% (rowPack 1375)

/-- The stored number is `rowPack 1375`. -/
theorem entries1375_eq : rowPack 1375 = entries1375 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
