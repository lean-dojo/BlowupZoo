/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests106

/-!
# The rows 920 to 927 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `920` to `927` of the mesh `β_j = j π / 2820`?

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

* `entries0920` to `entries0927` (one example, the November profile): the stored
  numbers.
* `entries0920_eq` to `entries0927_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `920` of the mesh, as the kernel computes them. -/
noncomputable def entries0920 : ℕ := kernel_nat% (rowPack 920)

/-- The stored number is `rowPack 920`. -/
theorem entries0920_eq : rowPack 920 = entries0920 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `921` of the mesh, as the kernel computes them. -/
noncomputable def entries0921 : ℕ := kernel_nat% (rowPack 921)

/-- The stored number is `rowPack 921`. -/
theorem entries0921_eq : rowPack 921 = entries0921 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `922` of the mesh, as the kernel computes them. -/
noncomputable def entries0922 : ℕ := kernel_nat% (rowPack 922)

/-- The stored number is `rowPack 922`. -/
theorem entries0922_eq : rowPack 922 = entries0922 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `923` of the mesh, as the kernel computes them. -/
noncomputable def entries0923 : ℕ := kernel_nat% (rowPack 923)

/-- The stored number is `rowPack 923`. -/
theorem entries0923_eq : rowPack 923 = entries0923 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `924` of the mesh, as the kernel computes them. -/
noncomputable def entries0924 : ℕ := kernel_nat% (rowPack 924)

/-- The stored number is `rowPack 924`. -/
theorem entries0924_eq : rowPack 924 = entries0924 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `925` of the mesh, as the kernel computes them. -/
noncomputable def entries0925 : ℕ := kernel_nat% (rowPack 925)

/-- The stored number is `rowPack 925`. -/
theorem entries0925_eq : rowPack 925 = entries0925 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `926` of the mesh, as the kernel computes them. -/
noncomputable def entries0926 : ℕ := kernel_nat% (rowPack 926)

/-- The stored number is `rowPack 926`. -/
theorem entries0926_eq : rowPack 926 = entries0926 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `927` of the mesh, as the kernel computes them. -/
noncomputable def entries0927 : ℕ := kernel_nat% (rowPack 927)

/-- The stored number is `rowPack 927`. -/
theorem entries0927_eq : rowPack 927 = entries0927 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
