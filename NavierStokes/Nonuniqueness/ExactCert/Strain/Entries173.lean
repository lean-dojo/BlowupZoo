/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests164

/-!
# The rows 1384 to 1391 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1384` to `1391` of the mesh `β_j = j π / 2820`?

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

* `entries1384` to `entries1391` (one example, the November profile): the stored
  numbers.
* `entries1384_eq` to `entries1391_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1384` of the mesh, as the kernel computes them. -/
noncomputable def entries1384 : ℕ := kernel_nat% (rowPack 1384)

/-- The stored number is `rowPack 1384`. -/
theorem entries1384_eq : rowPack 1384 = entries1384 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1385` of the mesh, as the kernel computes them. -/
noncomputable def entries1385 : ℕ := kernel_nat% (rowPack 1385)

/-- The stored number is `rowPack 1385`. -/
theorem entries1385_eq : rowPack 1385 = entries1385 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1386` of the mesh, as the kernel computes them. -/
noncomputable def entries1386 : ℕ := kernel_nat% (rowPack 1386)

/-- The stored number is `rowPack 1386`. -/
theorem entries1386_eq : rowPack 1386 = entries1386 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1387` of the mesh, as the kernel computes them. -/
noncomputable def entries1387 : ℕ := kernel_nat% (rowPack 1387)

/-- The stored number is `rowPack 1387`. -/
theorem entries1387_eq : rowPack 1387 = entries1387 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1388` of the mesh, as the kernel computes them. -/
noncomputable def entries1388 : ℕ := kernel_nat% (rowPack 1388)

/-- The stored number is `rowPack 1388`. -/
theorem entries1388_eq : rowPack 1388 = entries1388 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1389` of the mesh, as the kernel computes them. -/
noncomputable def entries1389 : ℕ := kernel_nat% (rowPack 1389)

/-- The stored number is `rowPack 1389`. -/
theorem entries1389_eq : rowPack 1389 = entries1389 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1390` of the mesh, as the kernel computes them. -/
noncomputable def entries1390 : ℕ := kernel_nat% (rowPack 1390)

/-- The stored number is `rowPack 1390`. -/
theorem entries1390_eq : rowPack 1390 = entries1390 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1391` of the mesh, as the kernel computes them. -/
noncomputable def entries1391 : ℕ := kernel_nat% (rowPack 1391)

/-- The stored number is `rowPack 1391`. -/
theorem entries1391_eq : rowPack 1391 = entries1391 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
