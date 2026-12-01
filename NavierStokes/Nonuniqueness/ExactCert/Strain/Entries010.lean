/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests001

/-!
# The rows 80 to 87 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `80` to `87` of the mesh `β_j = j π / 2820`?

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

* `entries0080` to `entries0087` (one example, the November profile): the stored
  numbers.
* `entries0080_eq` to `entries0087_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `80` of the mesh, as the kernel computes them. -/
noncomputable def entries0080 : ℕ := kernel_nat% (rowPack 80)

/-- The stored number is `rowPack 80`. -/
theorem entries0080_eq : rowPack 80 = entries0080 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `81` of the mesh, as the kernel computes them. -/
noncomputable def entries0081 : ℕ := kernel_nat% (rowPack 81)

/-- The stored number is `rowPack 81`. -/
theorem entries0081_eq : rowPack 81 = entries0081 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `82` of the mesh, as the kernel computes them. -/
noncomputable def entries0082 : ℕ := kernel_nat% (rowPack 82)

/-- The stored number is `rowPack 82`. -/
theorem entries0082_eq : rowPack 82 = entries0082 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `83` of the mesh, as the kernel computes them. -/
noncomputable def entries0083 : ℕ := kernel_nat% (rowPack 83)

/-- The stored number is `rowPack 83`. -/
theorem entries0083_eq : rowPack 83 = entries0083 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `84` of the mesh, as the kernel computes them. -/
noncomputable def entries0084 : ℕ := kernel_nat% (rowPack 84)

/-- The stored number is `rowPack 84`. -/
theorem entries0084_eq : rowPack 84 = entries0084 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `85` of the mesh, as the kernel computes them. -/
noncomputable def entries0085 : ℕ := kernel_nat% (rowPack 85)

/-- The stored number is `rowPack 85`. -/
theorem entries0085_eq : rowPack 85 = entries0085 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `86` of the mesh, as the kernel computes them. -/
noncomputable def entries0086 : ℕ := kernel_nat% (rowPack 86)

/-- The stored number is `rowPack 86`. -/
theorem entries0086_eq : rowPack 86 = entries0086 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `87` of the mesh, as the kernel computes them. -/
noncomputable def entries0087 : ℕ := kernel_nat% (rowPack 87)

/-- The stored number is `rowPack 87`. -/
theorem entries0087_eq : rowPack 87 = entries0087 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
