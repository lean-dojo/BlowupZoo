/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests049

/-!
# The rows 464 to 471 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `464` to `471` of the mesh `β_j = j π / 2820`?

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

* `entries0464` to `entries0471` (one example, the November profile): the stored
  numbers.
* `entries0464_eq` to `entries0471_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `464` of the mesh, as the kernel computes them. -/
noncomputable def entries0464 : ℕ := kernel_nat% (rowPack 464)

/-- The stored number is `rowPack 464`. -/
theorem entries0464_eq : rowPack 464 = entries0464 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `465` of the mesh, as the kernel computes them. -/
noncomputable def entries0465 : ℕ := kernel_nat% (rowPack 465)

/-- The stored number is `rowPack 465`. -/
theorem entries0465_eq : rowPack 465 = entries0465 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `466` of the mesh, as the kernel computes them. -/
noncomputable def entries0466 : ℕ := kernel_nat% (rowPack 466)

/-- The stored number is `rowPack 466`. -/
theorem entries0466_eq : rowPack 466 = entries0466 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `467` of the mesh, as the kernel computes them. -/
noncomputable def entries0467 : ℕ := kernel_nat% (rowPack 467)

/-- The stored number is `rowPack 467`. -/
theorem entries0467_eq : rowPack 467 = entries0467 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `468` of the mesh, as the kernel computes them. -/
noncomputable def entries0468 : ℕ := kernel_nat% (rowPack 468)

/-- The stored number is `rowPack 468`. -/
theorem entries0468_eq : rowPack 468 = entries0468 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `469` of the mesh, as the kernel computes them. -/
noncomputable def entries0469 : ℕ := kernel_nat% (rowPack 469)

/-- The stored number is `rowPack 469`. -/
theorem entries0469_eq : rowPack 469 = entries0469 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `470` of the mesh, as the kernel computes them. -/
noncomputable def entries0470 : ℕ := kernel_nat% (rowPack 470)

/-- The stored number is `rowPack 470`. -/
theorem entries0470_eq : rowPack 470 = entries0470 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `471` of the mesh, as the kernel computes them. -/
noncomputable def entries0471 : ℕ := kernel_nat% (rowPack 471)

/-- The stored number is `rowPack 471`. -/
theorem entries0471_eq : rowPack 471 = entries0471 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
