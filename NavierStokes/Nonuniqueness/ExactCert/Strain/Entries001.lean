/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 8 to 15 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `8` to `15` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0008` to `entries0015` (one example, the November profile): the stored
  numbers.
* `entries0008_eq` to `entries0015_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `8` of the mesh, as the kernel computes them. -/
noncomputable def entries0008 : ℕ := kernel_nat% (rowPack 8)

/-- The stored number is `rowPack 8`. -/
theorem entries0008_eq : rowPack 8 = entries0008 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `9` of the mesh, as the kernel computes them. -/
noncomputable def entries0009 : ℕ := kernel_nat% (rowPack 9)

/-- The stored number is `rowPack 9`. -/
theorem entries0009_eq : rowPack 9 = entries0009 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `10` of the mesh, as the kernel computes them. -/
noncomputable def entries0010 : ℕ := kernel_nat% (rowPack 10)

/-- The stored number is `rowPack 10`. -/
theorem entries0010_eq : rowPack 10 = entries0010 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `11` of the mesh, as the kernel computes them. -/
noncomputable def entries0011 : ℕ := kernel_nat% (rowPack 11)

/-- The stored number is `rowPack 11`. -/
theorem entries0011_eq : rowPack 11 = entries0011 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `12` of the mesh, as the kernel computes them. -/
noncomputable def entries0012 : ℕ := kernel_nat% (rowPack 12)

/-- The stored number is `rowPack 12`. -/
theorem entries0012_eq : rowPack 12 = entries0012 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `13` of the mesh, as the kernel computes them. -/
noncomputable def entries0013 : ℕ := kernel_nat% (rowPack 13)

/-- The stored number is `rowPack 13`. -/
theorem entries0013_eq : rowPack 13 = entries0013 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `14` of the mesh, as the kernel computes them. -/
noncomputable def entries0014 : ℕ := kernel_nat% (rowPack 14)

/-- The stored number is `rowPack 14`. -/
theorem entries0014_eq : rowPack 14 = entries0014 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `15` of the mesh, as the kernel computes them. -/
noncomputable def entries0015 : ℕ := kernel_nat% (rowPack 15)

/-- The stored number is `rowPack 15`. -/
theorem entries0015_eq : rowPack 15 = entries0015 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
