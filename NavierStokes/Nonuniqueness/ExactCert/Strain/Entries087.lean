/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests078

/-!
# The rows 696 to 703 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `696` to `703` of the mesh `β_j = j π / 2820`?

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

* `entries0696` to `entries0703` (one example, the November profile): the stored
  numbers.
* `entries0696_eq` to `entries0703_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `696` of the mesh, as the kernel computes them. -/
noncomputable def entries0696 : ℕ := kernel_nat% (rowPack 696)

/-- The stored number is `rowPack 696`. -/
theorem entries0696_eq : rowPack 696 = entries0696 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `697` of the mesh, as the kernel computes them. -/
noncomputable def entries0697 : ℕ := kernel_nat% (rowPack 697)

/-- The stored number is `rowPack 697`. -/
theorem entries0697_eq : rowPack 697 = entries0697 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `698` of the mesh, as the kernel computes them. -/
noncomputable def entries0698 : ℕ := kernel_nat% (rowPack 698)

/-- The stored number is `rowPack 698`. -/
theorem entries0698_eq : rowPack 698 = entries0698 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `699` of the mesh, as the kernel computes them. -/
noncomputable def entries0699 : ℕ := kernel_nat% (rowPack 699)

/-- The stored number is `rowPack 699`. -/
theorem entries0699_eq : rowPack 699 = entries0699 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `700` of the mesh, as the kernel computes them. -/
noncomputable def entries0700 : ℕ := kernel_nat% (rowPack 700)

/-- The stored number is `rowPack 700`. -/
theorem entries0700_eq : rowPack 700 = entries0700 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `701` of the mesh, as the kernel computes them. -/
noncomputable def entries0701 : ℕ := kernel_nat% (rowPack 701)

/-- The stored number is `rowPack 701`. -/
theorem entries0701_eq : rowPack 701 = entries0701 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `702` of the mesh, as the kernel computes them. -/
noncomputable def entries0702 : ℕ := kernel_nat% (rowPack 702)

/-- The stored number is `rowPack 702`. -/
theorem entries0702_eq : rowPack 702 = entries0702 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `703` of the mesh, as the kernel computes them. -/
noncomputable def entries0703 : ℕ := kernel_nat% (rowPack 703)

/-- The stored number is `rowPack 703`. -/
theorem entries0703_eq : rowPack 703 = entries0703 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
