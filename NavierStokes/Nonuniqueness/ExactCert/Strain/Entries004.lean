/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 32 to 39 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `32` to `39` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0032` to `entries0039` (one example, the November profile): the stored
  numbers.
* `entries0032_eq` to `entries0039_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `32` of the mesh, as the kernel computes them. -/
noncomputable def entries0032 : ℕ := kernel_nat% (rowPack 32)

/-- The stored number is `rowPack 32`. -/
theorem entries0032_eq : rowPack 32 = entries0032 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `33` of the mesh, as the kernel computes them. -/
noncomputable def entries0033 : ℕ := kernel_nat% (rowPack 33)

/-- The stored number is `rowPack 33`. -/
theorem entries0033_eq : rowPack 33 = entries0033 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `34` of the mesh, as the kernel computes them. -/
noncomputable def entries0034 : ℕ := kernel_nat% (rowPack 34)

/-- The stored number is `rowPack 34`. -/
theorem entries0034_eq : rowPack 34 = entries0034 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `35` of the mesh, as the kernel computes them. -/
noncomputable def entries0035 : ℕ := kernel_nat% (rowPack 35)

/-- The stored number is `rowPack 35`. -/
theorem entries0035_eq : rowPack 35 = entries0035 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `36` of the mesh, as the kernel computes them. -/
noncomputable def entries0036 : ℕ := kernel_nat% (rowPack 36)

/-- The stored number is `rowPack 36`. -/
theorem entries0036_eq : rowPack 36 = entries0036 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `37` of the mesh, as the kernel computes them. -/
noncomputable def entries0037 : ℕ := kernel_nat% (rowPack 37)

/-- The stored number is `rowPack 37`. -/
theorem entries0037_eq : rowPack 37 = entries0037 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `38` of the mesh, as the kernel computes them. -/
noncomputable def entries0038 : ℕ := kernel_nat% (rowPack 38)

/-- The stored number is `rowPack 38`. -/
theorem entries0038_eq : rowPack 38 = entries0038 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `39` of the mesh, as the kernel computes them. -/
noncomputable def entries0039 : ℕ := kernel_nat% (rowPack 39)

/-- The stored number is `rowPack 39`. -/
theorem entries0039_eq : rowPack 39 = entries0039 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
