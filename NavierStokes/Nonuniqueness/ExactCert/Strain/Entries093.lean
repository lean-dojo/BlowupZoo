/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests084

/-!
# The rows 744 to 751 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `744` to `751` of the mesh `β_j = j π / 2820`?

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

* `entries0744` to `entries0751` (one example, the November profile): the stored
  numbers.
* `entries0744_eq` to `entries0751_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `744` of the mesh, as the kernel computes them. -/
noncomputable def entries0744 : ℕ := kernel_nat% (rowPack 744)

/-- The stored number is `rowPack 744`. -/
theorem entries0744_eq : rowPack 744 = entries0744 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `745` of the mesh, as the kernel computes them. -/
noncomputable def entries0745 : ℕ := kernel_nat% (rowPack 745)

/-- The stored number is `rowPack 745`. -/
theorem entries0745_eq : rowPack 745 = entries0745 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `746` of the mesh, as the kernel computes them. -/
noncomputable def entries0746 : ℕ := kernel_nat% (rowPack 746)

/-- The stored number is `rowPack 746`. -/
theorem entries0746_eq : rowPack 746 = entries0746 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `747` of the mesh, as the kernel computes them. -/
noncomputable def entries0747 : ℕ := kernel_nat% (rowPack 747)

/-- The stored number is `rowPack 747`. -/
theorem entries0747_eq : rowPack 747 = entries0747 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `748` of the mesh, as the kernel computes them. -/
noncomputable def entries0748 : ℕ := kernel_nat% (rowPack 748)

/-- The stored number is `rowPack 748`. -/
theorem entries0748_eq : rowPack 748 = entries0748 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `749` of the mesh, as the kernel computes them. -/
noncomputable def entries0749 : ℕ := kernel_nat% (rowPack 749)

/-- The stored number is `rowPack 749`. -/
theorem entries0749_eq : rowPack 749 = entries0749 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `750` of the mesh, as the kernel computes them. -/
noncomputable def entries0750 : ℕ := kernel_nat% (rowPack 750)

/-- The stored number is `rowPack 750`. -/
theorem entries0750_eq : rowPack 750 = entries0750 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `751` of the mesh, as the kernel computes them. -/
noncomputable def entries0751 : ℕ := kernel_nat% (rowPack 751)

/-- The stored number is `rowPack 751`. -/
theorem entries0751_eq : rowPack 751 = entries0751 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
