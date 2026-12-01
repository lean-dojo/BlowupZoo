/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests066

/-!
# The rows 600 to 607 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `600` to `607` of the mesh `β_j = j π / 2820`?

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

* `entries0600` to `entries0607` (one example, the November profile): the stored
  numbers.
* `entries0600_eq` to `entries0607_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `600` of the mesh, as the kernel computes them. -/
noncomputable def entries0600 : ℕ := kernel_nat% (rowPack 600)

/-- The stored number is `rowPack 600`. -/
theorem entries0600_eq : rowPack 600 = entries0600 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `601` of the mesh, as the kernel computes them. -/
noncomputable def entries0601 : ℕ := kernel_nat% (rowPack 601)

/-- The stored number is `rowPack 601`. -/
theorem entries0601_eq : rowPack 601 = entries0601 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `602` of the mesh, as the kernel computes them. -/
noncomputable def entries0602 : ℕ := kernel_nat% (rowPack 602)

/-- The stored number is `rowPack 602`. -/
theorem entries0602_eq : rowPack 602 = entries0602 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `603` of the mesh, as the kernel computes them. -/
noncomputable def entries0603 : ℕ := kernel_nat% (rowPack 603)

/-- The stored number is `rowPack 603`. -/
theorem entries0603_eq : rowPack 603 = entries0603 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `604` of the mesh, as the kernel computes them. -/
noncomputable def entries0604 : ℕ := kernel_nat% (rowPack 604)

/-- The stored number is `rowPack 604`. -/
theorem entries0604_eq : rowPack 604 = entries0604 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `605` of the mesh, as the kernel computes them. -/
noncomputable def entries0605 : ℕ := kernel_nat% (rowPack 605)

/-- The stored number is `rowPack 605`. -/
theorem entries0605_eq : rowPack 605 = entries0605 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `606` of the mesh, as the kernel computes them. -/
noncomputable def entries0606 : ℕ := kernel_nat% (rowPack 606)

/-- The stored number is `rowPack 606`. -/
theorem entries0606_eq : rowPack 606 = entries0606 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `607` of the mesh, as the kernel computes them. -/
noncomputable def entries0607 : ℕ := kernel_nat% (rowPack 607)

/-- The stored number is `rowPack 607`. -/
theorem entries0607_eq : rowPack 607 = entries0607 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
