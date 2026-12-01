/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests010

/-!
# The rows 152 to 159 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `152` to `159` of the mesh `β_j = j π / 2820`?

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

* `entries0152` to `entries0159` (one example, the November profile): the stored
  numbers.
* `entries0152_eq` to `entries0159_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `152` of the mesh, as the kernel computes them. -/
noncomputable def entries0152 : ℕ := kernel_nat% (rowPack 152)

/-- The stored number is `rowPack 152`. -/
theorem entries0152_eq : rowPack 152 = entries0152 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `153` of the mesh, as the kernel computes them. -/
noncomputable def entries0153 : ℕ := kernel_nat% (rowPack 153)

/-- The stored number is `rowPack 153`. -/
theorem entries0153_eq : rowPack 153 = entries0153 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `154` of the mesh, as the kernel computes them. -/
noncomputable def entries0154 : ℕ := kernel_nat% (rowPack 154)

/-- The stored number is `rowPack 154`. -/
theorem entries0154_eq : rowPack 154 = entries0154 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `155` of the mesh, as the kernel computes them. -/
noncomputable def entries0155 : ℕ := kernel_nat% (rowPack 155)

/-- The stored number is `rowPack 155`. -/
theorem entries0155_eq : rowPack 155 = entries0155 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `156` of the mesh, as the kernel computes them. -/
noncomputable def entries0156 : ℕ := kernel_nat% (rowPack 156)

/-- The stored number is `rowPack 156`. -/
theorem entries0156_eq : rowPack 156 = entries0156 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `157` of the mesh, as the kernel computes them. -/
noncomputable def entries0157 : ℕ := kernel_nat% (rowPack 157)

/-- The stored number is `rowPack 157`. -/
theorem entries0157_eq : rowPack 157 = entries0157 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `158` of the mesh, as the kernel computes them. -/
noncomputable def entries0158 : ℕ := kernel_nat% (rowPack 158)

/-- The stored number is `rowPack 158`. -/
theorem entries0158_eq : rowPack 158 = entries0158 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `159` of the mesh, as the kernel computes them. -/
noncomputable def entries0159 : ℕ := kernel_nat% (rowPack 159)

/-- The stored number is `rowPack 159`. -/
theorem entries0159_eq : rowPack 159 = entries0159 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
