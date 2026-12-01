/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests002

/-!
# The rows 88 to 95 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `88` to `95` of the mesh `β_j = j π / 2820`?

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

* `entries0088` to `entries0095` (one example, the November profile): the stored
  numbers.
* `entries0088_eq` to `entries0095_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `88` of the mesh, as the kernel computes them. -/
noncomputable def entries0088 : ℕ := kernel_nat% (rowPack 88)

/-- The stored number is `rowPack 88`. -/
theorem entries0088_eq : rowPack 88 = entries0088 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `89` of the mesh, as the kernel computes them. -/
noncomputable def entries0089 : ℕ := kernel_nat% (rowPack 89)

/-- The stored number is `rowPack 89`. -/
theorem entries0089_eq : rowPack 89 = entries0089 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `90` of the mesh, as the kernel computes them. -/
noncomputable def entries0090 : ℕ := kernel_nat% (rowPack 90)

/-- The stored number is `rowPack 90`. -/
theorem entries0090_eq : rowPack 90 = entries0090 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `91` of the mesh, as the kernel computes them. -/
noncomputable def entries0091 : ℕ := kernel_nat% (rowPack 91)

/-- The stored number is `rowPack 91`. -/
theorem entries0091_eq : rowPack 91 = entries0091 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `92` of the mesh, as the kernel computes them. -/
noncomputable def entries0092 : ℕ := kernel_nat% (rowPack 92)

/-- The stored number is `rowPack 92`. -/
theorem entries0092_eq : rowPack 92 = entries0092 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `93` of the mesh, as the kernel computes them. -/
noncomputable def entries0093 : ℕ := kernel_nat% (rowPack 93)

/-- The stored number is `rowPack 93`. -/
theorem entries0093_eq : rowPack 93 = entries0093 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `94` of the mesh, as the kernel computes them. -/
noncomputable def entries0094 : ℕ := kernel_nat% (rowPack 94)

/-- The stored number is `rowPack 94`. -/
theorem entries0094_eq : rowPack 94 = entries0094 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `95` of the mesh, as the kernel computes them. -/
noncomputable def entries0095 : ℕ := kernel_nat% (rowPack 95)

/-- The stored number is `rowPack 95`. -/
theorem entries0095_eq : rowPack 95 = entries0095 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
