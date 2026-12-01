/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests082

/-!
# The rows 728 to 735 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `728` to `735` of the mesh `β_j = j π / 2820`?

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

* `entries0728` to `entries0735` (one example, the November profile): the stored
  numbers.
* `entries0728_eq` to `entries0735_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `728` of the mesh, as the kernel computes them. -/
noncomputable def entries0728 : ℕ := kernel_nat% (rowPack 728)

/-- The stored number is `rowPack 728`. -/
theorem entries0728_eq : rowPack 728 = entries0728 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `729` of the mesh, as the kernel computes them. -/
noncomputable def entries0729 : ℕ := kernel_nat% (rowPack 729)

/-- The stored number is `rowPack 729`. -/
theorem entries0729_eq : rowPack 729 = entries0729 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `730` of the mesh, as the kernel computes them. -/
noncomputable def entries0730 : ℕ := kernel_nat% (rowPack 730)

/-- The stored number is `rowPack 730`. -/
theorem entries0730_eq : rowPack 730 = entries0730 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `731` of the mesh, as the kernel computes them. -/
noncomputable def entries0731 : ℕ := kernel_nat% (rowPack 731)

/-- The stored number is `rowPack 731`. -/
theorem entries0731_eq : rowPack 731 = entries0731 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `732` of the mesh, as the kernel computes them. -/
noncomputable def entries0732 : ℕ := kernel_nat% (rowPack 732)

/-- The stored number is `rowPack 732`. -/
theorem entries0732_eq : rowPack 732 = entries0732 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `733` of the mesh, as the kernel computes them. -/
noncomputable def entries0733 : ℕ := kernel_nat% (rowPack 733)

/-- The stored number is `rowPack 733`. -/
theorem entries0733_eq : rowPack 733 = entries0733 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `734` of the mesh, as the kernel computes them. -/
noncomputable def entries0734 : ℕ := kernel_nat% (rowPack 734)

/-- The stored number is `rowPack 734`. -/
theorem entries0734_eq : rowPack 734 = entries0734 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `735` of the mesh, as the kernel computes them. -/
noncomputable def entries0735 : ℕ := kernel_nat% (rowPack 735)

/-- The stored number is `rowPack 735`. -/
theorem entries0735_eq : rowPack 735 = entries0735 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
