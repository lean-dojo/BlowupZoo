/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests161

/-!
# The rows 1360 to 1367 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1360` to `1367` of the mesh `β_j = j π / 2820`?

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

* `entries1360` to `entries1367` (one example, the November profile): the stored
  numbers.
* `entries1360_eq` to `entries1367_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1360` of the mesh, as the kernel computes them. -/
noncomputable def entries1360 : ℕ := kernel_nat% (rowPack 1360)

/-- The stored number is `rowPack 1360`. -/
theorem entries1360_eq : rowPack 1360 = entries1360 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1361` of the mesh, as the kernel computes them. -/
noncomputable def entries1361 : ℕ := kernel_nat% (rowPack 1361)

/-- The stored number is `rowPack 1361`. -/
theorem entries1361_eq : rowPack 1361 = entries1361 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1362` of the mesh, as the kernel computes them. -/
noncomputable def entries1362 : ℕ := kernel_nat% (rowPack 1362)

/-- The stored number is `rowPack 1362`. -/
theorem entries1362_eq : rowPack 1362 = entries1362 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1363` of the mesh, as the kernel computes them. -/
noncomputable def entries1363 : ℕ := kernel_nat% (rowPack 1363)

/-- The stored number is `rowPack 1363`. -/
theorem entries1363_eq : rowPack 1363 = entries1363 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1364` of the mesh, as the kernel computes them. -/
noncomputable def entries1364 : ℕ := kernel_nat% (rowPack 1364)

/-- The stored number is `rowPack 1364`. -/
theorem entries1364_eq : rowPack 1364 = entries1364 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1365` of the mesh, as the kernel computes them. -/
noncomputable def entries1365 : ℕ := kernel_nat% (rowPack 1365)

/-- The stored number is `rowPack 1365`. -/
theorem entries1365_eq : rowPack 1365 = entries1365 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1366` of the mesh, as the kernel computes them. -/
noncomputable def entries1366 : ℕ := kernel_nat% (rowPack 1366)

/-- The stored number is `rowPack 1366`. -/
theorem entries1366_eq : rowPack 1366 = entries1366 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1367` of the mesh, as the kernel computes them. -/
noncomputable def entries1367 : ℕ := kernel_nat% (rowPack 1367)

/-- The stored number is `rowPack 1367`. -/
theorem entries1367_eq : rowPack 1367 = entries1367 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
