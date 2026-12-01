/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests062

/-!
# The rows 568 to 575 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `568` to `575` of the mesh `β_j = j π / 2820`?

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

* `entries0568` to `entries0575` (one example, the November profile): the stored
  numbers.
* `entries0568_eq` to `entries0575_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `568` of the mesh, as the kernel computes them. -/
noncomputable def entries0568 : ℕ := kernel_nat% (rowPack 568)

/-- The stored number is `rowPack 568`. -/
theorem entries0568_eq : rowPack 568 = entries0568 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `569` of the mesh, as the kernel computes them. -/
noncomputable def entries0569 : ℕ := kernel_nat% (rowPack 569)

/-- The stored number is `rowPack 569`. -/
theorem entries0569_eq : rowPack 569 = entries0569 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `570` of the mesh, as the kernel computes them. -/
noncomputable def entries0570 : ℕ := kernel_nat% (rowPack 570)

/-- The stored number is `rowPack 570`. -/
theorem entries0570_eq : rowPack 570 = entries0570 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `571` of the mesh, as the kernel computes them. -/
noncomputable def entries0571 : ℕ := kernel_nat% (rowPack 571)

/-- The stored number is `rowPack 571`. -/
theorem entries0571_eq : rowPack 571 = entries0571 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `572` of the mesh, as the kernel computes them. -/
noncomputable def entries0572 : ℕ := kernel_nat% (rowPack 572)

/-- The stored number is `rowPack 572`. -/
theorem entries0572_eq : rowPack 572 = entries0572 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `573` of the mesh, as the kernel computes them. -/
noncomputable def entries0573 : ℕ := kernel_nat% (rowPack 573)

/-- The stored number is `rowPack 573`. -/
theorem entries0573_eq : rowPack 573 = entries0573 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `574` of the mesh, as the kernel computes them. -/
noncomputable def entries0574 : ℕ := kernel_nat% (rowPack 574)

/-- The stored number is `rowPack 574`. -/
theorem entries0574_eq : rowPack 574 = entries0574 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `575` of the mesh, as the kernel computes them. -/
noncomputable def entries0575 : ℕ := kernel_nat% (rowPack 575)

/-- The stored number is `rowPack 575`. -/
theorem entries0575_eq : rowPack 575 = entries0575 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
