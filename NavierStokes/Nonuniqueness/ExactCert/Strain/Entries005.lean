/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The rows 40 to 47 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `40` to `47` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next.

## Main results

* `entries0040` to `entries0047` (one example, the November profile): the stored
  numbers.
* `entries0040_eq` to `entries0047_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `40` of the mesh, as the kernel computes them. -/
noncomputable def entries0040 : ℕ := kernel_nat% (rowPack 40)

/-- The stored number is `rowPack 40`. -/
theorem entries0040_eq : rowPack 40 = entries0040 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `41` of the mesh, as the kernel computes them. -/
noncomputable def entries0041 : ℕ := kernel_nat% (rowPack 41)

/-- The stored number is `rowPack 41`. -/
theorem entries0041_eq : rowPack 41 = entries0041 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `42` of the mesh, as the kernel computes them. -/
noncomputable def entries0042 : ℕ := kernel_nat% (rowPack 42)

/-- The stored number is `rowPack 42`. -/
theorem entries0042_eq : rowPack 42 = entries0042 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `43` of the mesh, as the kernel computes them. -/
noncomputable def entries0043 : ℕ := kernel_nat% (rowPack 43)

/-- The stored number is `rowPack 43`. -/
theorem entries0043_eq : rowPack 43 = entries0043 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `44` of the mesh, as the kernel computes them. -/
noncomputable def entries0044 : ℕ := kernel_nat% (rowPack 44)

/-- The stored number is `rowPack 44`. -/
theorem entries0044_eq : rowPack 44 = entries0044 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `45` of the mesh, as the kernel computes them. -/
noncomputable def entries0045 : ℕ := kernel_nat% (rowPack 45)

/-- The stored number is `rowPack 45`. -/
theorem entries0045_eq : rowPack 45 = entries0045 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `46` of the mesh, as the kernel computes them. -/
noncomputable def entries0046 : ℕ := kernel_nat% (rowPack 46)

/-- The stored number is `rowPack 46`. -/
theorem entries0046_eq : rowPack 46 = entries0046 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `47` of the mesh, as the kernel computes them. -/
noncomputable def entries0047 : ℕ := kernel_nat% (rowPack 47)

/-- The stored number is `rowPack 47`. -/
theorem entries0047_eq : rowPack 47 = entries0047 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
