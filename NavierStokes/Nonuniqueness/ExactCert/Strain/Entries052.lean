/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests043

/-!
# The rows 416 to 423 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `416` to `423` of the mesh `β_j = j π / 2820`?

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

* `entries0416` to `entries0423` (one example, the November profile): the stored
  numbers.
* `entries0416_eq` to `entries0423_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `416` of the mesh, as the kernel computes them. -/
noncomputable def entries0416 : ℕ := kernel_nat% (rowPack 416)

/-- The stored number is `rowPack 416`. -/
theorem entries0416_eq : rowPack 416 = entries0416 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `417` of the mesh, as the kernel computes them. -/
noncomputable def entries0417 : ℕ := kernel_nat% (rowPack 417)

/-- The stored number is `rowPack 417`. -/
theorem entries0417_eq : rowPack 417 = entries0417 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `418` of the mesh, as the kernel computes them. -/
noncomputable def entries0418 : ℕ := kernel_nat% (rowPack 418)

/-- The stored number is `rowPack 418`. -/
theorem entries0418_eq : rowPack 418 = entries0418 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `419` of the mesh, as the kernel computes them. -/
noncomputable def entries0419 : ℕ := kernel_nat% (rowPack 419)

/-- The stored number is `rowPack 419`. -/
theorem entries0419_eq : rowPack 419 = entries0419 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `420` of the mesh, as the kernel computes them. -/
noncomputable def entries0420 : ℕ := kernel_nat% (rowPack 420)

/-- The stored number is `rowPack 420`. -/
theorem entries0420_eq : rowPack 420 = entries0420 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `421` of the mesh, as the kernel computes them. -/
noncomputable def entries0421 : ℕ := kernel_nat% (rowPack 421)

/-- The stored number is `rowPack 421`. -/
theorem entries0421_eq : rowPack 421 = entries0421 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `422` of the mesh, as the kernel computes them. -/
noncomputable def entries0422 : ℕ := kernel_nat% (rowPack 422)

/-- The stored number is `rowPack 422`. -/
theorem entries0422_eq : rowPack 422 = entries0422 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `423` of the mesh, as the kernel computes them. -/
noncomputable def entries0423 : ℕ := kernel_nat% (rowPack 423)

/-- The stored number is `rowPack 423`. -/
theorem entries0423_eq : rowPack 423 = entries0423 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
