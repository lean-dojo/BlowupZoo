/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests072

/-!
# The rows 648 to 655 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `648` to `655` of the mesh `β_j = j π / 2820`?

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

* `entries0648` to `entries0655` (one example, the November profile): the stored
  numbers.
* `entries0648_eq` to `entries0655_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `648` of the mesh, as the kernel computes them. -/
noncomputable def entries0648 : ℕ := kernel_nat% (rowPack 648)

/-- The stored number is `rowPack 648`. -/
theorem entries0648_eq : rowPack 648 = entries0648 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `649` of the mesh, as the kernel computes them. -/
noncomputable def entries0649 : ℕ := kernel_nat% (rowPack 649)

/-- The stored number is `rowPack 649`. -/
theorem entries0649_eq : rowPack 649 = entries0649 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `650` of the mesh, as the kernel computes them. -/
noncomputable def entries0650 : ℕ := kernel_nat% (rowPack 650)

/-- The stored number is `rowPack 650`. -/
theorem entries0650_eq : rowPack 650 = entries0650 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `651` of the mesh, as the kernel computes them. -/
noncomputable def entries0651 : ℕ := kernel_nat% (rowPack 651)

/-- The stored number is `rowPack 651`. -/
theorem entries0651_eq : rowPack 651 = entries0651 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `652` of the mesh, as the kernel computes them. -/
noncomputable def entries0652 : ℕ := kernel_nat% (rowPack 652)

/-- The stored number is `rowPack 652`. -/
theorem entries0652_eq : rowPack 652 = entries0652 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `653` of the mesh, as the kernel computes them. -/
noncomputable def entries0653 : ℕ := kernel_nat% (rowPack 653)

/-- The stored number is `rowPack 653`. -/
theorem entries0653_eq : rowPack 653 = entries0653 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `654` of the mesh, as the kernel computes them. -/
noncomputable def entries0654 : ℕ := kernel_nat% (rowPack 654)

/-- The stored number is `rowPack 654`. -/
theorem entries0654_eq : rowPack 654 = entries0654 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `655` of the mesh, as the kernel computes them. -/
noncomputable def entries0655 : ℕ := kernel_nat% (rowPack 655)

/-- The stored number is `rowPack 655`. -/
theorem entries0655_eq : rowPack 655 = entries0655 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
