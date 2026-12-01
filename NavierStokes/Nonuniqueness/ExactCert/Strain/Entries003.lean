/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 24 to 31 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `24` to `31` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0024` to `entries0031` (one example, the November profile): the stored
  numbers.
* `entries0024_eq` to `entries0031_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `24` of the mesh, as the kernel computes them. -/
noncomputable def entries0024 : ℕ := kernel_nat% (rowPack 24)

/-- The stored number is `rowPack 24`. -/
theorem entries0024_eq : rowPack 24 = entries0024 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `25` of the mesh, as the kernel computes them. -/
noncomputable def entries0025 : ℕ := kernel_nat% (rowPack 25)

/-- The stored number is `rowPack 25`. -/
theorem entries0025_eq : rowPack 25 = entries0025 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `26` of the mesh, as the kernel computes them. -/
noncomputable def entries0026 : ℕ := kernel_nat% (rowPack 26)

/-- The stored number is `rowPack 26`. -/
theorem entries0026_eq : rowPack 26 = entries0026 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `27` of the mesh, as the kernel computes them. -/
noncomputable def entries0027 : ℕ := kernel_nat% (rowPack 27)

/-- The stored number is `rowPack 27`. -/
theorem entries0027_eq : rowPack 27 = entries0027 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `28` of the mesh, as the kernel computes them. -/
noncomputable def entries0028 : ℕ := kernel_nat% (rowPack 28)

/-- The stored number is `rowPack 28`. -/
theorem entries0028_eq : rowPack 28 = entries0028 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `29` of the mesh, as the kernel computes them. -/
noncomputable def entries0029 : ℕ := kernel_nat% (rowPack 29)

/-- The stored number is `rowPack 29`. -/
theorem entries0029_eq : rowPack 29 = entries0029 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `30` of the mesh, as the kernel computes them. -/
noncomputable def entries0030 : ℕ := kernel_nat% (rowPack 30)

/-- The stored number is `rowPack 30`. -/
theorem entries0030_eq : rowPack 30 = entries0030 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `31` of the mesh, as the kernel computes them. -/
noncomputable def entries0031 : ℕ := kernel_nat% (rowPack 31)

/-- The stored number is `rowPack 31`. -/
theorem entries0031_eq : rowPack 31 = entries0031 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
