/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests044

/-!
# The rows 424 to 431 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `424` to `431` of the mesh `β_j = j π / 2820`?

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

* `entries0424` to `entries0431` (one example, the November profile): the stored
  numbers.
* `entries0424_eq` to `entries0431_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `424` of the mesh, as the kernel computes them. -/
noncomputable def entries0424 : ℕ := kernel_nat% (rowPack 424)

/-- The stored number is `rowPack 424`. -/
theorem entries0424_eq : rowPack 424 = entries0424 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `425` of the mesh, as the kernel computes them. -/
noncomputable def entries0425 : ℕ := kernel_nat% (rowPack 425)

/-- The stored number is `rowPack 425`. -/
theorem entries0425_eq : rowPack 425 = entries0425 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `426` of the mesh, as the kernel computes them. -/
noncomputable def entries0426 : ℕ := kernel_nat% (rowPack 426)

/-- The stored number is `rowPack 426`. -/
theorem entries0426_eq : rowPack 426 = entries0426 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `427` of the mesh, as the kernel computes them. -/
noncomputable def entries0427 : ℕ := kernel_nat% (rowPack 427)

/-- The stored number is `rowPack 427`. -/
theorem entries0427_eq : rowPack 427 = entries0427 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `428` of the mesh, as the kernel computes them. -/
noncomputable def entries0428 : ℕ := kernel_nat% (rowPack 428)

/-- The stored number is `rowPack 428`. -/
theorem entries0428_eq : rowPack 428 = entries0428 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `429` of the mesh, as the kernel computes them. -/
noncomputable def entries0429 : ℕ := kernel_nat% (rowPack 429)

/-- The stored number is `rowPack 429`. -/
theorem entries0429_eq : rowPack 429 = entries0429 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `430` of the mesh, as the kernel computes them. -/
noncomputable def entries0430 : ℕ := kernel_nat% (rowPack 430)

/-- The stored number is `rowPack 430`. -/
theorem entries0430_eq : rowPack 430 = entries0430 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `431` of the mesh, as the kernel computes them. -/
noncomputable def entries0431 : ℕ := kernel_nat% (rowPack 431)

/-- The stored number is `rowPack 431`. -/
theorem entries0431_eq : rowPack 431 = entries0431 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
