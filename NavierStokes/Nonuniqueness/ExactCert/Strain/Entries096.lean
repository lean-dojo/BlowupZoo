/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests087

/-!
# The rows 768 to 775 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `768` to `775` of the mesh `β_j = j π / 2820`?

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

* `entries0768` to `entries0775` (one example, the November profile): the stored
  numbers.
* `entries0768_eq` to `entries0775_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `768` of the mesh, as the kernel computes them. -/
noncomputable def entries0768 : ℕ := kernel_nat% (rowPack 768)

/-- The stored number is `rowPack 768`. -/
theorem entries0768_eq : rowPack 768 = entries0768 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `769` of the mesh, as the kernel computes them. -/
noncomputable def entries0769 : ℕ := kernel_nat% (rowPack 769)

/-- The stored number is `rowPack 769`. -/
theorem entries0769_eq : rowPack 769 = entries0769 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `770` of the mesh, as the kernel computes them. -/
noncomputable def entries0770 : ℕ := kernel_nat% (rowPack 770)

/-- The stored number is `rowPack 770`. -/
theorem entries0770_eq : rowPack 770 = entries0770 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `771` of the mesh, as the kernel computes them. -/
noncomputable def entries0771 : ℕ := kernel_nat% (rowPack 771)

/-- The stored number is `rowPack 771`. -/
theorem entries0771_eq : rowPack 771 = entries0771 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `772` of the mesh, as the kernel computes them. -/
noncomputable def entries0772 : ℕ := kernel_nat% (rowPack 772)

/-- The stored number is `rowPack 772`. -/
theorem entries0772_eq : rowPack 772 = entries0772 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `773` of the mesh, as the kernel computes them. -/
noncomputable def entries0773 : ℕ := kernel_nat% (rowPack 773)

/-- The stored number is `rowPack 773`. -/
theorem entries0773_eq : rowPack 773 = entries0773 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `774` of the mesh, as the kernel computes them. -/
noncomputable def entries0774 : ℕ := kernel_nat% (rowPack 774)

/-- The stored number is `rowPack 774`. -/
theorem entries0774_eq : rowPack 774 = entries0774 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `775` of the mesh, as the kernel computes them. -/
noncomputable def entries0775 : ℕ := kernel_nat% (rowPack 775)

/-- The stored number is `rowPack 775`. -/
theorem entries0775_eq : rowPack 775 = entries0775 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
