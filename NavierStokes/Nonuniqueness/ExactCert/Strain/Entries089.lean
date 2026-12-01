/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests080

/-!
# The rows 712 to 719 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `712` to `719` of the mesh `β_j = j π / 2820`?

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

* `entries0712` to `entries0719` (one example, the November profile): the stored
  numbers.
* `entries0712_eq` to `entries0719_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `712` of the mesh, as the kernel computes them. -/
noncomputable def entries0712 : ℕ := kernel_nat% (rowPack 712)

/-- The stored number is `rowPack 712`. -/
theorem entries0712_eq : rowPack 712 = entries0712 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `713` of the mesh, as the kernel computes them. -/
noncomputable def entries0713 : ℕ := kernel_nat% (rowPack 713)

/-- The stored number is `rowPack 713`. -/
theorem entries0713_eq : rowPack 713 = entries0713 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `714` of the mesh, as the kernel computes them. -/
noncomputable def entries0714 : ℕ := kernel_nat% (rowPack 714)

/-- The stored number is `rowPack 714`. -/
theorem entries0714_eq : rowPack 714 = entries0714 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `715` of the mesh, as the kernel computes them. -/
noncomputable def entries0715 : ℕ := kernel_nat% (rowPack 715)

/-- The stored number is `rowPack 715`. -/
theorem entries0715_eq : rowPack 715 = entries0715 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `716` of the mesh, as the kernel computes them. -/
noncomputable def entries0716 : ℕ := kernel_nat% (rowPack 716)

/-- The stored number is `rowPack 716`. -/
theorem entries0716_eq : rowPack 716 = entries0716 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `717` of the mesh, as the kernel computes them. -/
noncomputable def entries0717 : ℕ := kernel_nat% (rowPack 717)

/-- The stored number is `rowPack 717`. -/
theorem entries0717_eq : rowPack 717 = entries0717 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `718` of the mesh, as the kernel computes them. -/
noncomputable def entries0718 : ℕ := kernel_nat% (rowPack 718)

/-- The stored number is `rowPack 718`. -/
theorem entries0718_eq : rowPack 718 = entries0718 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `719` of the mesh, as the kernel computes them. -/
noncomputable def entries0719 : ℕ := kernel_nat% (rowPack 719)

/-- The stored number is `rowPack 719`. -/
theorem entries0719_eq : rowPack 719 = entries0719 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
