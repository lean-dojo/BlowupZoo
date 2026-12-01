/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests034

/-!
# The rows 344 to 351 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `344` to `351` of the mesh `β_j = j π / 2820`?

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

* `entries0344` to `entries0351` (one example, the November profile): the stored
  numbers.
* `entries0344_eq` to `entries0351_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `344` of the mesh, as the kernel computes them. -/
noncomputable def entries0344 : ℕ := kernel_nat% (rowPack 344)

/-- The stored number is `rowPack 344`. -/
theorem entries0344_eq : rowPack 344 = entries0344 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `345` of the mesh, as the kernel computes them. -/
noncomputable def entries0345 : ℕ := kernel_nat% (rowPack 345)

/-- The stored number is `rowPack 345`. -/
theorem entries0345_eq : rowPack 345 = entries0345 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `346` of the mesh, as the kernel computes them. -/
noncomputable def entries0346 : ℕ := kernel_nat% (rowPack 346)

/-- The stored number is `rowPack 346`. -/
theorem entries0346_eq : rowPack 346 = entries0346 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `347` of the mesh, as the kernel computes them. -/
noncomputable def entries0347 : ℕ := kernel_nat% (rowPack 347)

/-- The stored number is `rowPack 347`. -/
theorem entries0347_eq : rowPack 347 = entries0347 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `348` of the mesh, as the kernel computes them. -/
noncomputable def entries0348 : ℕ := kernel_nat% (rowPack 348)

/-- The stored number is `rowPack 348`. -/
theorem entries0348_eq : rowPack 348 = entries0348 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `349` of the mesh, as the kernel computes them. -/
noncomputable def entries0349 : ℕ := kernel_nat% (rowPack 349)

/-- The stored number is `rowPack 349`. -/
theorem entries0349_eq : rowPack 349 = entries0349 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `350` of the mesh, as the kernel computes them. -/
noncomputable def entries0350 : ℕ := kernel_nat% (rowPack 350)

/-- The stored number is `rowPack 350`. -/
theorem entries0350_eq : rowPack 350 = entries0350 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `351` of the mesh, as the kernel computes them. -/
noncomputable def entries0351 : ℕ := kernel_nat% (rowPack 351)

/-- The stored number is `rowPack 351`. -/
theorem entries0351_eq : rowPack 351 = entries0351 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
