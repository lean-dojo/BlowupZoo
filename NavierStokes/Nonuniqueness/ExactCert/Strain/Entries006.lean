/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 48 to 55 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `48` to `55` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0048` to `entries0055` (one example, the November profile): the stored
  numbers.
* `entries0048_eq` to `entries0055_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `48` of the mesh, as the kernel computes them. -/
noncomputable def entries0048 : ℕ := kernel_nat% (rowPack 48)

/-- The stored number is `rowPack 48`. -/
theorem entries0048_eq : rowPack 48 = entries0048 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `49` of the mesh, as the kernel computes them. -/
noncomputable def entries0049 : ℕ := kernel_nat% (rowPack 49)

/-- The stored number is `rowPack 49`. -/
theorem entries0049_eq : rowPack 49 = entries0049 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `50` of the mesh, as the kernel computes them. -/
noncomputable def entries0050 : ℕ := kernel_nat% (rowPack 50)

/-- The stored number is `rowPack 50`. -/
theorem entries0050_eq : rowPack 50 = entries0050 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `51` of the mesh, as the kernel computes them. -/
noncomputable def entries0051 : ℕ := kernel_nat% (rowPack 51)

/-- The stored number is `rowPack 51`. -/
theorem entries0051_eq : rowPack 51 = entries0051 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `52` of the mesh, as the kernel computes them. -/
noncomputable def entries0052 : ℕ := kernel_nat% (rowPack 52)

/-- The stored number is `rowPack 52`. -/
theorem entries0052_eq : rowPack 52 = entries0052 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `53` of the mesh, as the kernel computes them. -/
noncomputable def entries0053 : ℕ := kernel_nat% (rowPack 53)

/-- The stored number is `rowPack 53`. -/
theorem entries0053_eq : rowPack 53 = entries0053 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `54` of the mesh, as the kernel computes them. -/
noncomputable def entries0054 : ℕ := kernel_nat% (rowPack 54)

/-- The stored number is `rowPack 54`. -/
theorem entries0054_eq : rowPack 54 = entries0054 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `55` of the mesh, as the kernel computes them. -/
noncomputable def entries0055 : ℕ := kernel_nat% (rowPack 55)

/-- The stored number is `rowPack 55`. -/
theorem entries0055_eq : rowPack 55 = entries0055 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
