/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests057

/-!
# The rows 528 to 535 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `528` to `535` of the mesh `β_j = j π / 2820`?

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

* `entries0528` to `entries0535` (one example, the November profile): the stored
  numbers.
* `entries0528_eq` to `entries0535_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `528` of the mesh, as the kernel computes them. -/
noncomputable def entries0528 : ℕ := kernel_nat% (rowPack 528)

/-- The stored number is `rowPack 528`. -/
theorem entries0528_eq : rowPack 528 = entries0528 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `529` of the mesh, as the kernel computes them. -/
noncomputable def entries0529 : ℕ := kernel_nat% (rowPack 529)

/-- The stored number is `rowPack 529`. -/
theorem entries0529_eq : rowPack 529 = entries0529 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `530` of the mesh, as the kernel computes them. -/
noncomputable def entries0530 : ℕ := kernel_nat% (rowPack 530)

/-- The stored number is `rowPack 530`. -/
theorem entries0530_eq : rowPack 530 = entries0530 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `531` of the mesh, as the kernel computes them. -/
noncomputable def entries0531 : ℕ := kernel_nat% (rowPack 531)

/-- The stored number is `rowPack 531`. -/
theorem entries0531_eq : rowPack 531 = entries0531 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `532` of the mesh, as the kernel computes them. -/
noncomputable def entries0532 : ℕ := kernel_nat% (rowPack 532)

/-- The stored number is `rowPack 532`. -/
theorem entries0532_eq : rowPack 532 = entries0532 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `533` of the mesh, as the kernel computes them. -/
noncomputable def entries0533 : ℕ := kernel_nat% (rowPack 533)

/-- The stored number is `rowPack 533`. -/
theorem entries0533_eq : rowPack 533 = entries0533 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `534` of the mesh, as the kernel computes them. -/
noncomputable def entries0534 : ℕ := kernel_nat% (rowPack 534)

/-- The stored number is `rowPack 534`. -/
theorem entries0534_eq : rowPack 534 = entries0534 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `535` of the mesh, as the kernel computes them. -/
noncomputable def entries0535 : ℕ := kernel_nat% (rowPack 535)

/-- The stored number is `rowPack 535`. -/
theorem entries0535_eq : rowPack 535 = entries0535 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
