/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests160

/-!
# The rows 1352 to 1359 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1352` to `1359` of the mesh `β_j = j π / 2820`?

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

* `entries1352` to `entries1359` (one example, the November profile): the stored
  numbers.
* `entries1352_eq` to `entries1359_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1352` of the mesh, as the kernel computes them. -/
noncomputable def entries1352 : ℕ := kernel_nat% (rowPack 1352)

/-- The stored number is `rowPack 1352`. -/
theorem entries1352_eq : rowPack 1352 = entries1352 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1353` of the mesh, as the kernel computes them. -/
noncomputable def entries1353 : ℕ := kernel_nat% (rowPack 1353)

/-- The stored number is `rowPack 1353`. -/
theorem entries1353_eq : rowPack 1353 = entries1353 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1354` of the mesh, as the kernel computes them. -/
noncomputable def entries1354 : ℕ := kernel_nat% (rowPack 1354)

/-- The stored number is `rowPack 1354`. -/
theorem entries1354_eq : rowPack 1354 = entries1354 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1355` of the mesh, as the kernel computes them. -/
noncomputable def entries1355 : ℕ := kernel_nat% (rowPack 1355)

/-- The stored number is `rowPack 1355`. -/
theorem entries1355_eq : rowPack 1355 = entries1355 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1356` of the mesh, as the kernel computes them. -/
noncomputable def entries1356 : ℕ := kernel_nat% (rowPack 1356)

/-- The stored number is `rowPack 1356`. -/
theorem entries1356_eq : rowPack 1356 = entries1356 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1357` of the mesh, as the kernel computes them. -/
noncomputable def entries1357 : ℕ := kernel_nat% (rowPack 1357)

/-- The stored number is `rowPack 1357`. -/
theorem entries1357_eq : rowPack 1357 = entries1357 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1358` of the mesh, as the kernel computes them. -/
noncomputable def entries1358 : ℕ := kernel_nat% (rowPack 1358)

/-- The stored number is `rowPack 1358`. -/
theorem entries1358_eq : rowPack 1358 = entries1358 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1359` of the mesh, as the kernel computes them. -/
noncomputable def entries1359 : ℕ := kernel_nat% (rowPack 1359)

/-- The stored number is `rowPack 1359`. -/
theorem entries1359_eq : rowPack 1359 = entries1359 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
