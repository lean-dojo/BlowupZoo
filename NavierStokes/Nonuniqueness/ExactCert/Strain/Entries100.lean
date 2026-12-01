/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests091

/-!
# The rows 800 to 807 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `800` to `807` of the mesh `β_j = j π / 2820`?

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

* `entries0800` to `entries0807` (one example, the November profile): the stored
  numbers.
* `entries0800_eq` to `entries0807_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `800` of the mesh, as the kernel computes them. -/
noncomputable def entries0800 : ℕ := kernel_nat% (rowPack 800)

/-- The stored number is `rowPack 800`. -/
theorem entries0800_eq : rowPack 800 = entries0800 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `801` of the mesh, as the kernel computes them. -/
noncomputable def entries0801 : ℕ := kernel_nat% (rowPack 801)

/-- The stored number is `rowPack 801`. -/
theorem entries0801_eq : rowPack 801 = entries0801 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `802` of the mesh, as the kernel computes them. -/
noncomputable def entries0802 : ℕ := kernel_nat% (rowPack 802)

/-- The stored number is `rowPack 802`. -/
theorem entries0802_eq : rowPack 802 = entries0802 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `803` of the mesh, as the kernel computes them. -/
noncomputable def entries0803 : ℕ := kernel_nat% (rowPack 803)

/-- The stored number is `rowPack 803`. -/
theorem entries0803_eq : rowPack 803 = entries0803 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `804` of the mesh, as the kernel computes them. -/
noncomputable def entries0804 : ℕ := kernel_nat% (rowPack 804)

/-- The stored number is `rowPack 804`. -/
theorem entries0804_eq : rowPack 804 = entries0804 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `805` of the mesh, as the kernel computes them. -/
noncomputable def entries0805 : ℕ := kernel_nat% (rowPack 805)

/-- The stored number is `rowPack 805`. -/
theorem entries0805_eq : rowPack 805 = entries0805 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `806` of the mesh, as the kernel computes them. -/
noncomputable def entries0806 : ℕ := kernel_nat% (rowPack 806)

/-- The stored number is `rowPack 806`. -/
theorem entries0806_eq : rowPack 806 = entries0806 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `807` of the mesh, as the kernel computes them. -/
noncomputable def entries0807 : ℕ := kernel_nat% (rowPack 807)

/-- The stored number is `rowPack 807`. -/
theorem entries0807_eq : rowPack 807 = entries0807 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
