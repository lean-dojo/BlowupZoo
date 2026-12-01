/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 56 to 63 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `56` to `63` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0056` to `entries0063` (one example, the November profile): the stored
  numbers.
* `entries0056_eq` to `entries0063_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `56` of the mesh, as the kernel computes them. -/
noncomputable def entries0056 : ℕ := kernel_nat% (rowPack 56)

/-- The stored number is `rowPack 56`. -/
theorem entries0056_eq : rowPack 56 = entries0056 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `57` of the mesh, as the kernel computes them. -/
noncomputable def entries0057 : ℕ := kernel_nat% (rowPack 57)

/-- The stored number is `rowPack 57`. -/
theorem entries0057_eq : rowPack 57 = entries0057 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `58` of the mesh, as the kernel computes them. -/
noncomputable def entries0058 : ℕ := kernel_nat% (rowPack 58)

/-- The stored number is `rowPack 58`. -/
theorem entries0058_eq : rowPack 58 = entries0058 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `59` of the mesh, as the kernel computes them. -/
noncomputable def entries0059 : ℕ := kernel_nat% (rowPack 59)

/-- The stored number is `rowPack 59`. -/
theorem entries0059_eq : rowPack 59 = entries0059 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `60` of the mesh, as the kernel computes them. -/
noncomputable def entries0060 : ℕ := kernel_nat% (rowPack 60)

/-- The stored number is `rowPack 60`. -/
theorem entries0060_eq : rowPack 60 = entries0060 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `61` of the mesh, as the kernel computes them. -/
noncomputable def entries0061 : ℕ := kernel_nat% (rowPack 61)

/-- The stored number is `rowPack 61`. -/
theorem entries0061_eq : rowPack 61 = entries0061 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `62` of the mesh, as the kernel computes them. -/
noncomputable def entries0062 : ℕ := kernel_nat% (rowPack 62)

/-- The stored number is `rowPack 62`. -/
theorem entries0062_eq : rowPack 62 = entries0062 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `63` of the mesh, as the kernel computes them. -/
noncomputable def entries0063 : ℕ := kernel_nat% (rowPack 63)

/-- The stored number is `rowPack 63`. -/
theorem entries0063_eq : rowPack 63 = entries0063 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
