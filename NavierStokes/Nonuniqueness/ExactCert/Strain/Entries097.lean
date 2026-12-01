/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests088

/-!
# The rows 776 to 783 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `776` to `783` of the mesh `β_j = j π / 2820`?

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

* `entries0776` to `entries0783` (one example, the November profile): the stored
  numbers.
* `entries0776_eq` to `entries0783_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `776` of the mesh, as the kernel computes them. -/
noncomputable def entries0776 : ℕ := kernel_nat% (rowPack 776)

/-- The stored number is `rowPack 776`. -/
theorem entries0776_eq : rowPack 776 = entries0776 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `777` of the mesh, as the kernel computes them. -/
noncomputable def entries0777 : ℕ := kernel_nat% (rowPack 777)

/-- The stored number is `rowPack 777`. -/
theorem entries0777_eq : rowPack 777 = entries0777 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `778` of the mesh, as the kernel computes them. -/
noncomputable def entries0778 : ℕ := kernel_nat% (rowPack 778)

/-- The stored number is `rowPack 778`. -/
theorem entries0778_eq : rowPack 778 = entries0778 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `779` of the mesh, as the kernel computes them. -/
noncomputable def entries0779 : ℕ := kernel_nat% (rowPack 779)

/-- The stored number is `rowPack 779`. -/
theorem entries0779_eq : rowPack 779 = entries0779 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `780` of the mesh, as the kernel computes them. -/
noncomputable def entries0780 : ℕ := kernel_nat% (rowPack 780)

/-- The stored number is `rowPack 780`. -/
theorem entries0780_eq : rowPack 780 = entries0780 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `781` of the mesh, as the kernel computes them. -/
noncomputable def entries0781 : ℕ := kernel_nat% (rowPack 781)

/-- The stored number is `rowPack 781`. -/
theorem entries0781_eq : rowPack 781 = entries0781 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `782` of the mesh, as the kernel computes them. -/
noncomputable def entries0782 : ℕ := kernel_nat% (rowPack 782)

/-- The stored number is `rowPack 782`. -/
theorem entries0782_eq : rowPack 782 = entries0782 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `783` of the mesh, as the kernel computes them. -/
noncomputable def entries0783 : ℕ := kernel_nat% (rowPack 783)

/-- The stored number is `rowPack 783`. -/
theorem entries0783_eq : rowPack 783 = entries0783 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
