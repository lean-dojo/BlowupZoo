/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests064

/-!
# The rows 584 to 591 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `584` to `591` of the mesh `β_j = j π / 2820`?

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

* `entries0584` to `entries0591` (one example, the November profile): the stored
  numbers.
* `entries0584_eq` to `entries0591_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `584` of the mesh, as the kernel computes them. -/
noncomputable def entries0584 : ℕ := kernel_nat% (rowPack 584)

/-- The stored number is `rowPack 584`. -/
theorem entries0584_eq : rowPack 584 = entries0584 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `585` of the mesh, as the kernel computes them. -/
noncomputable def entries0585 : ℕ := kernel_nat% (rowPack 585)

/-- The stored number is `rowPack 585`. -/
theorem entries0585_eq : rowPack 585 = entries0585 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `586` of the mesh, as the kernel computes them. -/
noncomputable def entries0586 : ℕ := kernel_nat% (rowPack 586)

/-- The stored number is `rowPack 586`. -/
theorem entries0586_eq : rowPack 586 = entries0586 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `587` of the mesh, as the kernel computes them. -/
noncomputable def entries0587 : ℕ := kernel_nat% (rowPack 587)

/-- The stored number is `rowPack 587`. -/
theorem entries0587_eq : rowPack 587 = entries0587 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `588` of the mesh, as the kernel computes them. -/
noncomputable def entries0588 : ℕ := kernel_nat% (rowPack 588)

/-- The stored number is `rowPack 588`. -/
theorem entries0588_eq : rowPack 588 = entries0588 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `589` of the mesh, as the kernel computes them. -/
noncomputable def entries0589 : ℕ := kernel_nat% (rowPack 589)

/-- The stored number is `rowPack 589`. -/
theorem entries0589_eq : rowPack 589 = entries0589 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `590` of the mesh, as the kernel computes them. -/
noncomputable def entries0590 : ℕ := kernel_nat% (rowPack 590)

/-- The stored number is `rowPack 590`. -/
theorem entries0590_eq : rowPack 590 = entries0590 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `591` of the mesh, as the kernel computes them. -/
noncomputable def entries0591 : ℕ := kernel_nat% (rowPack 591)

/-- The stored number is `rowPack 591`. -/
theorem entries0591_eq : rowPack 591 = entries0591 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
