/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests055

/-!
# The rows 512 to 519 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `512` to `519` of the mesh `β_j = j π / 2820`?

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

* `entries0512` to `entries0519` (one example, the November profile): the stored
  numbers.
* `entries0512_eq` to `entries0519_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `512` of the mesh, as the kernel computes them. -/
noncomputable def entries0512 : ℕ := kernel_nat% (rowPack 512)

/-- The stored number is `rowPack 512`. -/
theorem entries0512_eq : rowPack 512 = entries0512 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `513` of the mesh, as the kernel computes them. -/
noncomputable def entries0513 : ℕ := kernel_nat% (rowPack 513)

/-- The stored number is `rowPack 513`. -/
theorem entries0513_eq : rowPack 513 = entries0513 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `514` of the mesh, as the kernel computes them. -/
noncomputable def entries0514 : ℕ := kernel_nat% (rowPack 514)

/-- The stored number is `rowPack 514`. -/
theorem entries0514_eq : rowPack 514 = entries0514 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `515` of the mesh, as the kernel computes them. -/
noncomputable def entries0515 : ℕ := kernel_nat% (rowPack 515)

/-- The stored number is `rowPack 515`. -/
theorem entries0515_eq : rowPack 515 = entries0515 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `516` of the mesh, as the kernel computes them. -/
noncomputable def entries0516 : ℕ := kernel_nat% (rowPack 516)

/-- The stored number is `rowPack 516`. -/
theorem entries0516_eq : rowPack 516 = entries0516 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `517` of the mesh, as the kernel computes them. -/
noncomputable def entries0517 : ℕ := kernel_nat% (rowPack 517)

/-- The stored number is `rowPack 517`. -/
theorem entries0517_eq : rowPack 517 = entries0517 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `518` of the mesh, as the kernel computes them. -/
noncomputable def entries0518 : ℕ := kernel_nat% (rowPack 518)

/-- The stored number is `rowPack 518`. -/
theorem entries0518_eq : rowPack 518 = entries0518 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `519` of the mesh, as the kernel computes them. -/
noncomputable def entries0519 : ℕ := kernel_nat% (rowPack 519)

/-- The stored number is `rowPack 519`. -/
theorem entries0519_eq : rowPack 519 = entries0519 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
