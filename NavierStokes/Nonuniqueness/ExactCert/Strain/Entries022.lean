/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests013

/-!
# The rows 176 to 183 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `176` to `183` of the mesh `β_j = j π / 2820`?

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

* `entries0176` to `entries0183` (one example, the November profile): the stored
  numbers.
* `entries0176_eq` to `entries0183_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `176` of the mesh, as the kernel computes them. -/
noncomputable def entries0176 : ℕ := kernel_nat% (rowPack 176)

/-- The stored number is `rowPack 176`. -/
theorem entries0176_eq : rowPack 176 = entries0176 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `177` of the mesh, as the kernel computes them. -/
noncomputable def entries0177 : ℕ := kernel_nat% (rowPack 177)

/-- The stored number is `rowPack 177`. -/
theorem entries0177_eq : rowPack 177 = entries0177 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `178` of the mesh, as the kernel computes them. -/
noncomputable def entries0178 : ℕ := kernel_nat% (rowPack 178)

/-- The stored number is `rowPack 178`. -/
theorem entries0178_eq : rowPack 178 = entries0178 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `179` of the mesh, as the kernel computes them. -/
noncomputable def entries0179 : ℕ := kernel_nat% (rowPack 179)

/-- The stored number is `rowPack 179`. -/
theorem entries0179_eq : rowPack 179 = entries0179 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `180` of the mesh, as the kernel computes them. -/
noncomputable def entries0180 : ℕ := kernel_nat% (rowPack 180)

/-- The stored number is `rowPack 180`. -/
theorem entries0180_eq : rowPack 180 = entries0180 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `181` of the mesh, as the kernel computes them. -/
noncomputable def entries0181 : ℕ := kernel_nat% (rowPack 181)

/-- The stored number is `rowPack 181`. -/
theorem entries0181_eq : rowPack 181 = entries0181 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `182` of the mesh, as the kernel computes them. -/
noncomputable def entries0182 : ℕ := kernel_nat% (rowPack 182)

/-- The stored number is `rowPack 182`. -/
theorem entries0182_eq : rowPack 182 = entries0182 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `183` of the mesh, as the kernel computes them. -/
noncomputable def entries0183 : ℕ := kernel_nat% (rowPack 183)

/-- The stored number is `rowPack 183`. -/
theorem entries0183_eq : rowPack 183 = entries0183 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
