/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests065

/-!
# The rows 592 to 599 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `592` to `599` of the mesh `β_j = j π / 2820`?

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

* `entries0592` to `entries0599` (one example, the November profile): the stored
  numbers.
* `entries0592_eq` to `entries0599_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `592` of the mesh, as the kernel computes them. -/
noncomputable def entries0592 : ℕ := kernel_nat% (rowPack 592)

/-- The stored number is `rowPack 592`. -/
theorem entries0592_eq : rowPack 592 = entries0592 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `593` of the mesh, as the kernel computes them. -/
noncomputable def entries0593 : ℕ := kernel_nat% (rowPack 593)

/-- The stored number is `rowPack 593`. -/
theorem entries0593_eq : rowPack 593 = entries0593 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `594` of the mesh, as the kernel computes them. -/
noncomputable def entries0594 : ℕ := kernel_nat% (rowPack 594)

/-- The stored number is `rowPack 594`. -/
theorem entries0594_eq : rowPack 594 = entries0594 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `595` of the mesh, as the kernel computes them. -/
noncomputable def entries0595 : ℕ := kernel_nat% (rowPack 595)

/-- The stored number is `rowPack 595`. -/
theorem entries0595_eq : rowPack 595 = entries0595 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `596` of the mesh, as the kernel computes them. -/
noncomputable def entries0596 : ℕ := kernel_nat% (rowPack 596)

/-- The stored number is `rowPack 596`. -/
theorem entries0596_eq : rowPack 596 = entries0596 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `597` of the mesh, as the kernel computes them. -/
noncomputable def entries0597 : ℕ := kernel_nat% (rowPack 597)

/-- The stored number is `rowPack 597`. -/
theorem entries0597_eq : rowPack 597 = entries0597 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `598` of the mesh, as the kernel computes them. -/
noncomputable def entries0598 : ℕ := kernel_nat% (rowPack 598)

/-- The stored number is `rowPack 598`. -/
theorem entries0598_eq : rowPack 598 = entries0598 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `599` of the mesh, as the kernel computes them. -/
noncomputable def entries0599 : ℕ := kernel_nat% (rowPack 599)

/-- The stored number is `rowPack 599`. -/
theorem entries0599_eq : rowPack 599 = entries0599 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
