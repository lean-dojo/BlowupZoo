/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests104

/-!
# The rows 904 to 911 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `904` to `911` of the mesh `β_j = j π / 2820`?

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

* `entries0904` to `entries0911` (one example, the November profile): the stored
  numbers.
* `entries0904_eq` to `entries0911_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `904` of the mesh, as the kernel computes them. -/
noncomputable def entries0904 : ℕ := kernel_nat% (rowPack 904)

/-- The stored number is `rowPack 904`. -/
theorem entries0904_eq : rowPack 904 = entries0904 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `905` of the mesh, as the kernel computes them. -/
noncomputable def entries0905 : ℕ := kernel_nat% (rowPack 905)

/-- The stored number is `rowPack 905`. -/
theorem entries0905_eq : rowPack 905 = entries0905 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `906` of the mesh, as the kernel computes them. -/
noncomputable def entries0906 : ℕ := kernel_nat% (rowPack 906)

/-- The stored number is `rowPack 906`. -/
theorem entries0906_eq : rowPack 906 = entries0906 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `907` of the mesh, as the kernel computes them. -/
noncomputable def entries0907 : ℕ := kernel_nat% (rowPack 907)

/-- The stored number is `rowPack 907`. -/
theorem entries0907_eq : rowPack 907 = entries0907 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `908` of the mesh, as the kernel computes them. -/
noncomputable def entries0908 : ℕ := kernel_nat% (rowPack 908)

/-- The stored number is `rowPack 908`. -/
theorem entries0908_eq : rowPack 908 = entries0908 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `909` of the mesh, as the kernel computes them. -/
noncomputable def entries0909 : ℕ := kernel_nat% (rowPack 909)

/-- The stored number is `rowPack 909`. -/
theorem entries0909_eq : rowPack 909 = entries0909 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `910` of the mesh, as the kernel computes them. -/
noncomputable def entries0910 : ℕ := kernel_nat% (rowPack 910)

/-- The stored number is `rowPack 910`. -/
theorem entries0910_eq : rowPack 910 = entries0910 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `911` of the mesh, as the kernel computes them. -/
noncomputable def entries0911 : ℕ := kernel_nat% (rowPack 911)

/-- The stored number is `rowPack 911`. -/
theorem entries0911_eq : rowPack 911 = entries0911 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
