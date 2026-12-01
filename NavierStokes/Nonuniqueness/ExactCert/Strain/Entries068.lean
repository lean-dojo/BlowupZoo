/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests059

/-!
# The rows 544 to 551 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `544` to `551` of the mesh `β_j = j π / 2820`?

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

* `entries0544` to `entries0551` (one example, the November profile): the stored
  numbers.
* `entries0544_eq` to `entries0551_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `544` of the mesh, as the kernel computes them. -/
noncomputable def entries0544 : ℕ := kernel_nat% (rowPack 544)

/-- The stored number is `rowPack 544`. -/
theorem entries0544_eq : rowPack 544 = entries0544 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `545` of the mesh, as the kernel computes them. -/
noncomputable def entries0545 : ℕ := kernel_nat% (rowPack 545)

/-- The stored number is `rowPack 545`. -/
theorem entries0545_eq : rowPack 545 = entries0545 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `546` of the mesh, as the kernel computes them. -/
noncomputable def entries0546 : ℕ := kernel_nat% (rowPack 546)

/-- The stored number is `rowPack 546`. -/
theorem entries0546_eq : rowPack 546 = entries0546 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `547` of the mesh, as the kernel computes them. -/
noncomputable def entries0547 : ℕ := kernel_nat% (rowPack 547)

/-- The stored number is `rowPack 547`. -/
theorem entries0547_eq : rowPack 547 = entries0547 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `548` of the mesh, as the kernel computes them. -/
noncomputable def entries0548 : ℕ := kernel_nat% (rowPack 548)

/-- The stored number is `rowPack 548`. -/
theorem entries0548_eq : rowPack 548 = entries0548 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `549` of the mesh, as the kernel computes them. -/
noncomputable def entries0549 : ℕ := kernel_nat% (rowPack 549)

/-- The stored number is `rowPack 549`. -/
theorem entries0549_eq : rowPack 549 = entries0549 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `550` of the mesh, as the kernel computes them. -/
noncomputable def entries0550 : ℕ := kernel_nat% (rowPack 550)

/-- The stored number is `rowPack 550`. -/
theorem entries0550_eq : rowPack 550 = entries0550 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `551` of the mesh, as the kernel computes them. -/
noncomputable def entries0551 : ℕ := kernel_nat% (rowPack 551)

/-- The stored number is `rowPack 551`. -/
theorem entries0551_eq : rowPack 551 = entries0551 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
