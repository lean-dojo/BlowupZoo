/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests100

/-!
# The rows 872 to 879 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `872` to `879` of the mesh `β_j = j π / 2820`?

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

* `entries0872` to `entries0879` (one example, the November profile): the stored
  numbers.
* `entries0872_eq` to `entries0879_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `872` of the mesh, as the kernel computes them. -/
noncomputable def entries0872 : ℕ := kernel_nat% (rowPack 872)

/-- The stored number is `rowPack 872`. -/
theorem entries0872_eq : rowPack 872 = entries0872 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `873` of the mesh, as the kernel computes them. -/
noncomputable def entries0873 : ℕ := kernel_nat% (rowPack 873)

/-- The stored number is `rowPack 873`. -/
theorem entries0873_eq : rowPack 873 = entries0873 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `874` of the mesh, as the kernel computes them. -/
noncomputable def entries0874 : ℕ := kernel_nat% (rowPack 874)

/-- The stored number is `rowPack 874`. -/
theorem entries0874_eq : rowPack 874 = entries0874 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `875` of the mesh, as the kernel computes them. -/
noncomputable def entries0875 : ℕ := kernel_nat% (rowPack 875)

/-- The stored number is `rowPack 875`. -/
theorem entries0875_eq : rowPack 875 = entries0875 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `876` of the mesh, as the kernel computes them. -/
noncomputable def entries0876 : ℕ := kernel_nat% (rowPack 876)

/-- The stored number is `rowPack 876`. -/
theorem entries0876_eq : rowPack 876 = entries0876 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `877` of the mesh, as the kernel computes them. -/
noncomputable def entries0877 : ℕ := kernel_nat% (rowPack 877)

/-- The stored number is `rowPack 877`. -/
theorem entries0877_eq : rowPack 877 = entries0877 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `878` of the mesh, as the kernel computes them. -/
noncomputable def entries0878 : ℕ := kernel_nat% (rowPack 878)

/-- The stored number is `rowPack 878`. -/
theorem entries0878_eq : rowPack 878 = entries0878 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `879` of the mesh, as the kernel computes them. -/
noncomputable def entries0879 : ℕ := kernel_nat% (rowPack 879)

/-- The stored number is `rowPack 879`. -/
theorem entries0879_eq : rowPack 879 = entries0879 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
