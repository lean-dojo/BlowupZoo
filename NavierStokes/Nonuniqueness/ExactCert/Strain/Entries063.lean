/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests054

/-!
# The rows 504 to 511 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `504` to `511` of the mesh `β_j = j π / 2820`?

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

* `entries0504` to `entries0511` (one example, the November profile): the stored
  numbers.
* `entries0504_eq` to `entries0511_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `504` of the mesh, as the kernel computes them. -/
noncomputable def entries0504 : ℕ := kernel_nat% (rowPack 504)

/-- The stored number is `rowPack 504`. -/
theorem entries0504_eq : rowPack 504 = entries0504 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `505` of the mesh, as the kernel computes them. -/
noncomputable def entries0505 : ℕ := kernel_nat% (rowPack 505)

/-- The stored number is `rowPack 505`. -/
theorem entries0505_eq : rowPack 505 = entries0505 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `506` of the mesh, as the kernel computes them. -/
noncomputable def entries0506 : ℕ := kernel_nat% (rowPack 506)

/-- The stored number is `rowPack 506`. -/
theorem entries0506_eq : rowPack 506 = entries0506 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `507` of the mesh, as the kernel computes them. -/
noncomputable def entries0507 : ℕ := kernel_nat% (rowPack 507)

/-- The stored number is `rowPack 507`. -/
theorem entries0507_eq : rowPack 507 = entries0507 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `508` of the mesh, as the kernel computes them. -/
noncomputable def entries0508 : ℕ := kernel_nat% (rowPack 508)

/-- The stored number is `rowPack 508`. -/
theorem entries0508_eq : rowPack 508 = entries0508 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `509` of the mesh, as the kernel computes them. -/
noncomputable def entries0509 : ℕ := kernel_nat% (rowPack 509)

/-- The stored number is `rowPack 509`. -/
theorem entries0509_eq : rowPack 509 = entries0509 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `510` of the mesh, as the kernel computes them. -/
noncomputable def entries0510 : ℕ := kernel_nat% (rowPack 510)

/-- The stored number is `rowPack 510`. -/
theorem entries0510_eq : rowPack 510 = entries0510 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `511` of the mesh, as the kernel computes them. -/
noncomputable def entries0511 : ℕ := kernel_nat% (rowPack 511)

/-- The stored number is `rowPack 511`. -/
theorem entries0511_eq : rowPack 511 = entries0511 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
