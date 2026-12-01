/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests093

/-!
# The rows 816 to 823 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `816` to `823` of the mesh `β_j = j π / 2820`?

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

* `entries0816` to `entries0823` (one example, the November profile): the stored
  numbers.
* `entries0816_eq` to `entries0823_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `816` of the mesh, as the kernel computes them. -/
noncomputable def entries0816 : ℕ := kernel_nat% (rowPack 816)

/-- The stored number is `rowPack 816`. -/
theorem entries0816_eq : rowPack 816 = entries0816 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `817` of the mesh, as the kernel computes them. -/
noncomputable def entries0817 : ℕ := kernel_nat% (rowPack 817)

/-- The stored number is `rowPack 817`. -/
theorem entries0817_eq : rowPack 817 = entries0817 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `818` of the mesh, as the kernel computes them. -/
noncomputable def entries0818 : ℕ := kernel_nat% (rowPack 818)

/-- The stored number is `rowPack 818`. -/
theorem entries0818_eq : rowPack 818 = entries0818 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `819` of the mesh, as the kernel computes them. -/
noncomputable def entries0819 : ℕ := kernel_nat% (rowPack 819)

/-- The stored number is `rowPack 819`. -/
theorem entries0819_eq : rowPack 819 = entries0819 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `820` of the mesh, as the kernel computes them. -/
noncomputable def entries0820 : ℕ := kernel_nat% (rowPack 820)

/-- The stored number is `rowPack 820`. -/
theorem entries0820_eq : rowPack 820 = entries0820 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `821` of the mesh, as the kernel computes them. -/
noncomputable def entries0821 : ℕ := kernel_nat% (rowPack 821)

/-- The stored number is `rowPack 821`. -/
theorem entries0821_eq : rowPack 821 = entries0821 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `822` of the mesh, as the kernel computes them. -/
noncomputable def entries0822 : ℕ := kernel_nat% (rowPack 822)

/-- The stored number is `rowPack 822`. -/
theorem entries0822_eq : rowPack 822 = entries0822 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `823` of the mesh, as the kernel computes them. -/
noncomputable def entries0823 : ℕ := kernel_nat% (rowPack 823)

/-- The stored number is `rowPack 823`. -/
theorem entries0823_eq : rowPack 823 = entries0823 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
