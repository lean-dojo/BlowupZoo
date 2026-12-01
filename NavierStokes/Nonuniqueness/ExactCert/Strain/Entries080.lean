/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests071

/-!
# The rows 640 to 647 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `640` to `647` of the mesh `β_j = j π / 2820`?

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

* `entries0640` to `entries0647` (one example, the November profile): the stored
  numbers.
* `entries0640_eq` to `entries0647_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `640` of the mesh, as the kernel computes them. -/
noncomputable def entries0640 : ℕ := kernel_nat% (rowPack 640)

/-- The stored number is `rowPack 640`. -/
theorem entries0640_eq : rowPack 640 = entries0640 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `641` of the mesh, as the kernel computes them. -/
noncomputable def entries0641 : ℕ := kernel_nat% (rowPack 641)

/-- The stored number is `rowPack 641`. -/
theorem entries0641_eq : rowPack 641 = entries0641 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `642` of the mesh, as the kernel computes them. -/
noncomputable def entries0642 : ℕ := kernel_nat% (rowPack 642)

/-- The stored number is `rowPack 642`. -/
theorem entries0642_eq : rowPack 642 = entries0642 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `643` of the mesh, as the kernel computes them. -/
noncomputable def entries0643 : ℕ := kernel_nat% (rowPack 643)

/-- The stored number is `rowPack 643`. -/
theorem entries0643_eq : rowPack 643 = entries0643 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `644` of the mesh, as the kernel computes them. -/
noncomputable def entries0644 : ℕ := kernel_nat% (rowPack 644)

/-- The stored number is `rowPack 644`. -/
theorem entries0644_eq : rowPack 644 = entries0644 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `645` of the mesh, as the kernel computes them. -/
noncomputable def entries0645 : ℕ := kernel_nat% (rowPack 645)

/-- The stored number is `rowPack 645`. -/
theorem entries0645_eq : rowPack 645 = entries0645 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `646` of the mesh, as the kernel computes them. -/
noncomputable def entries0646 : ℕ := kernel_nat% (rowPack 646)

/-- The stored number is `rowPack 646`. -/
theorem entries0646_eq : rowPack 646 = entries0646 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `647` of the mesh, as the kernel computes them. -/
noncomputable def entries0647 : ℕ := kernel_nat% (rowPack 647)

/-- The stored number is `rowPack 647`. -/
theorem entries0647_eq : rowPack 647 = entries0647 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
