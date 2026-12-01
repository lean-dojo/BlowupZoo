/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests085

/-!
# The rows 752 to 759 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `752` to `759` of the mesh `β_j = j π / 2820`?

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

* `entries0752` to `entries0759` (one example, the November profile): the stored
  numbers.
* `entries0752_eq` to `entries0759_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `752` of the mesh, as the kernel computes them. -/
noncomputable def entries0752 : ℕ := kernel_nat% (rowPack 752)

/-- The stored number is `rowPack 752`. -/
theorem entries0752_eq : rowPack 752 = entries0752 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `753` of the mesh, as the kernel computes them. -/
noncomputable def entries0753 : ℕ := kernel_nat% (rowPack 753)

/-- The stored number is `rowPack 753`. -/
theorem entries0753_eq : rowPack 753 = entries0753 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `754` of the mesh, as the kernel computes them. -/
noncomputable def entries0754 : ℕ := kernel_nat% (rowPack 754)

/-- The stored number is `rowPack 754`. -/
theorem entries0754_eq : rowPack 754 = entries0754 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `755` of the mesh, as the kernel computes them. -/
noncomputable def entries0755 : ℕ := kernel_nat% (rowPack 755)

/-- The stored number is `rowPack 755`. -/
theorem entries0755_eq : rowPack 755 = entries0755 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `756` of the mesh, as the kernel computes them. -/
noncomputable def entries0756 : ℕ := kernel_nat% (rowPack 756)

/-- The stored number is `rowPack 756`. -/
theorem entries0756_eq : rowPack 756 = entries0756 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `757` of the mesh, as the kernel computes them. -/
noncomputable def entries0757 : ℕ := kernel_nat% (rowPack 757)

/-- The stored number is `rowPack 757`. -/
theorem entries0757_eq : rowPack 757 = entries0757 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `758` of the mesh, as the kernel computes them. -/
noncomputable def entries0758 : ℕ := kernel_nat% (rowPack 758)

/-- The stored number is `rowPack 758`. -/
theorem entries0758_eq : rowPack 758 = entries0758 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `759` of the mesh, as the kernel computes them. -/
noncomputable def entries0759 : ℕ := kernel_nat% (rowPack 759)

/-- The stored number is `rowPack 759`. -/
theorem entries0759_eq : rowPack 759 = entries0759 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
