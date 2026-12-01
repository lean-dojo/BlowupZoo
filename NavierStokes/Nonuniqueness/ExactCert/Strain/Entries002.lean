/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 16 to 23 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `16` to `23` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0016` to `entries0023` (one example, the November profile): the stored
  numbers.
* `entries0016_eq` to `entries0023_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `16` of the mesh, as the kernel computes them. -/
noncomputable def entries0016 : ℕ := kernel_nat% (rowPack 16)

/-- The stored number is `rowPack 16`. -/
theorem entries0016_eq : rowPack 16 = entries0016 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `17` of the mesh, as the kernel computes them. -/
noncomputable def entries0017 : ℕ := kernel_nat% (rowPack 17)

/-- The stored number is `rowPack 17`. -/
theorem entries0017_eq : rowPack 17 = entries0017 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `18` of the mesh, as the kernel computes them. -/
noncomputable def entries0018 : ℕ := kernel_nat% (rowPack 18)

/-- The stored number is `rowPack 18`. -/
theorem entries0018_eq : rowPack 18 = entries0018 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `19` of the mesh, as the kernel computes them. -/
noncomputable def entries0019 : ℕ := kernel_nat% (rowPack 19)

/-- The stored number is `rowPack 19`. -/
theorem entries0019_eq : rowPack 19 = entries0019 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `20` of the mesh, as the kernel computes them. -/
noncomputable def entries0020 : ℕ := kernel_nat% (rowPack 20)

/-- The stored number is `rowPack 20`. -/
theorem entries0020_eq : rowPack 20 = entries0020 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `21` of the mesh, as the kernel computes them. -/
noncomputable def entries0021 : ℕ := kernel_nat% (rowPack 21)

/-- The stored number is `rowPack 21`. -/
theorem entries0021_eq : rowPack 21 = entries0021 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `22` of the mesh, as the kernel computes them. -/
noncomputable def entries0022 : ℕ := kernel_nat% (rowPack 22)

/-- The stored number is `rowPack 22`. -/
theorem entries0022_eq : rowPack 22 = entries0022 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `23` of the mesh, as the kernel computes them. -/
noncomputable def entries0023 : ℕ := kernel_nat% (rowPack 23)

/-- The stored number is `rowPack 23`. -/
theorem entries0023_eq : rowPack 23 = entries0023 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
