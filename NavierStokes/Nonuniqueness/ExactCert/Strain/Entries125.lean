/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests116

/-!
# The rows 1000 to 1007 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1000` to `1007` of the mesh `β_j = j π / 2820`?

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

* `entries1000` to `entries1007` (one example, the November profile): the stored
  numbers.
* `entries1000_eq` to `entries1007_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1000` of the mesh, as the kernel computes them. -/
noncomputable def entries1000 : ℕ := kernel_nat% (rowPack 1000)

/-- The stored number is `rowPack 1000`. -/
theorem entries1000_eq : rowPack 1000 = entries1000 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1001` of the mesh, as the kernel computes them. -/
noncomputable def entries1001 : ℕ := kernel_nat% (rowPack 1001)

/-- The stored number is `rowPack 1001`. -/
theorem entries1001_eq : rowPack 1001 = entries1001 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1002` of the mesh, as the kernel computes them. -/
noncomputable def entries1002 : ℕ := kernel_nat% (rowPack 1002)

/-- The stored number is `rowPack 1002`. -/
theorem entries1002_eq : rowPack 1002 = entries1002 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1003` of the mesh, as the kernel computes them. -/
noncomputable def entries1003 : ℕ := kernel_nat% (rowPack 1003)

/-- The stored number is `rowPack 1003`. -/
theorem entries1003_eq : rowPack 1003 = entries1003 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1004` of the mesh, as the kernel computes them. -/
noncomputable def entries1004 : ℕ := kernel_nat% (rowPack 1004)

/-- The stored number is `rowPack 1004`. -/
theorem entries1004_eq : rowPack 1004 = entries1004 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1005` of the mesh, as the kernel computes them. -/
noncomputable def entries1005 : ℕ := kernel_nat% (rowPack 1005)

/-- The stored number is `rowPack 1005`. -/
theorem entries1005_eq : rowPack 1005 = entries1005 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1006` of the mesh, as the kernel computes them. -/
noncomputable def entries1006 : ℕ := kernel_nat% (rowPack 1006)

/-- The stored number is `rowPack 1006`. -/
theorem entries1006_eq : rowPack 1006 = entries1006 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1007` of the mesh, as the kernel computes them. -/
noncomputable def entries1007 : ℕ := kernel_nat% (rowPack 1007)

/-- The stored number is `rowPack 1007`. -/
theorem entries1007_eq : rowPack 1007 = entries1007 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
