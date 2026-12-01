/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 0 to 7 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `0` to `7` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0000` to `entries0007` (one example, the November profile): the stored
  numbers.
* `entries0000_eq` to `entries0007_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `0` of the mesh, as the kernel computes them. -/
noncomputable def entries0000 : ℕ := kernel_nat% (rowPack 0)

/-- The stored number is `rowPack 0`. -/
theorem entries0000_eq : rowPack 0 = entries0000 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1` of the mesh, as the kernel computes them. -/
noncomputable def entries0001 : ℕ := kernel_nat% (rowPack 1)

/-- The stored number is `rowPack 1`. -/
theorem entries0001_eq : rowPack 1 = entries0001 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `2` of the mesh, as the kernel computes them. -/
noncomputable def entries0002 : ℕ := kernel_nat% (rowPack 2)

/-- The stored number is `rowPack 2`. -/
theorem entries0002_eq : rowPack 2 = entries0002 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `3` of the mesh, as the kernel computes them. -/
noncomputable def entries0003 : ℕ := kernel_nat% (rowPack 3)

/-- The stored number is `rowPack 3`. -/
theorem entries0003_eq : rowPack 3 = entries0003 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `4` of the mesh, as the kernel computes them. -/
noncomputable def entries0004 : ℕ := kernel_nat% (rowPack 4)

/-- The stored number is `rowPack 4`. -/
theorem entries0004_eq : rowPack 4 = entries0004 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `5` of the mesh, as the kernel computes them. -/
noncomputable def entries0005 : ℕ := kernel_nat% (rowPack 5)

/-- The stored number is `rowPack 5`. -/
theorem entries0005_eq : rowPack 5 = entries0005 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `6` of the mesh, as the kernel computes them. -/
noncomputable def entries0006 : ℕ := kernel_nat% (rowPack 6)

/-- The stored number is `rowPack 6`. -/
theorem entries0006_eq : rowPack 6 = entries0006 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `7` of the mesh, as the kernel computes them. -/
noncomputable def entries0007 : ℕ := kernel_nat% (rowPack 7)

/-- The stored number is `rowPack 7`. -/
theorem entries0007_eq : rowPack 7 = entries0007 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
