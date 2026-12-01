/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests069

/-!
# The rows 624 to 631 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `624` to `631` of the mesh `β_j = j π / 2820`?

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

* `entries0624` to `entries0631` (one example, the November profile): the stored
  numbers.
* `entries0624_eq` to `entries0631_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `624` of the mesh, as the kernel computes them. -/
noncomputable def entries0624 : ℕ := kernel_nat% (rowPack 624)

/-- The stored number is `rowPack 624`. -/
theorem entries0624_eq : rowPack 624 = entries0624 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `625` of the mesh, as the kernel computes them. -/
noncomputable def entries0625 : ℕ := kernel_nat% (rowPack 625)

/-- The stored number is `rowPack 625`. -/
theorem entries0625_eq : rowPack 625 = entries0625 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `626` of the mesh, as the kernel computes them. -/
noncomputable def entries0626 : ℕ := kernel_nat% (rowPack 626)

/-- The stored number is `rowPack 626`. -/
theorem entries0626_eq : rowPack 626 = entries0626 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `627` of the mesh, as the kernel computes them. -/
noncomputable def entries0627 : ℕ := kernel_nat% (rowPack 627)

/-- The stored number is `rowPack 627`. -/
theorem entries0627_eq : rowPack 627 = entries0627 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `628` of the mesh, as the kernel computes them. -/
noncomputable def entries0628 : ℕ := kernel_nat% (rowPack 628)

/-- The stored number is `rowPack 628`. -/
theorem entries0628_eq : rowPack 628 = entries0628 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `629` of the mesh, as the kernel computes them. -/
noncomputable def entries0629 : ℕ := kernel_nat% (rowPack 629)

/-- The stored number is `rowPack 629`. -/
theorem entries0629_eq : rowPack 629 = entries0629 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `630` of the mesh, as the kernel computes them. -/
noncomputable def entries0630 : ℕ := kernel_nat% (rowPack 630)

/-- The stored number is `rowPack 630`. -/
theorem entries0630_eq : rowPack 630 = entries0630 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `631` of the mesh, as the kernel computes them. -/
noncomputable def entries0631 : ℕ := kernel_nat% (rowPack 631)

/-- The stored number is `rowPack 631`. -/
theorem entries0631_eq : rowPack 631 = entries0631 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
