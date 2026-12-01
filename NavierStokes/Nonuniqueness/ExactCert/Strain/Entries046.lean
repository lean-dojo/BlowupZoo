/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests037

/-!
# The rows 368 to 375 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `368` to `375` of the mesh `β_j = j π / 2820`?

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

* `entries0368` to `entries0375` (one example, the November profile): the stored
  numbers.
* `entries0368_eq` to `entries0375_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `368` of the mesh, as the kernel computes them. -/
noncomputable def entries0368 : ℕ := kernel_nat% (rowPack 368)

/-- The stored number is `rowPack 368`. -/
theorem entries0368_eq : rowPack 368 = entries0368 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `369` of the mesh, as the kernel computes them. -/
noncomputable def entries0369 : ℕ := kernel_nat% (rowPack 369)

/-- The stored number is `rowPack 369`. -/
theorem entries0369_eq : rowPack 369 = entries0369 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `370` of the mesh, as the kernel computes them. -/
noncomputable def entries0370 : ℕ := kernel_nat% (rowPack 370)

/-- The stored number is `rowPack 370`. -/
theorem entries0370_eq : rowPack 370 = entries0370 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `371` of the mesh, as the kernel computes them. -/
noncomputable def entries0371 : ℕ := kernel_nat% (rowPack 371)

/-- The stored number is `rowPack 371`. -/
theorem entries0371_eq : rowPack 371 = entries0371 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `372` of the mesh, as the kernel computes them. -/
noncomputable def entries0372 : ℕ := kernel_nat% (rowPack 372)

/-- The stored number is `rowPack 372`. -/
theorem entries0372_eq : rowPack 372 = entries0372 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `373` of the mesh, as the kernel computes them. -/
noncomputable def entries0373 : ℕ := kernel_nat% (rowPack 373)

/-- The stored number is `rowPack 373`. -/
theorem entries0373_eq : rowPack 373 = entries0373 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `374` of the mesh, as the kernel computes them. -/
noncomputable def entries0374 : ℕ := kernel_nat% (rowPack 374)

/-- The stored number is `rowPack 374`. -/
theorem entries0374_eq : rowPack 374 = entries0374 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `375` of the mesh, as the kernel computes them. -/
noncomputable def entries0375 : ℕ := kernel_nat% (rowPack 375)

/-- The stored number is `rowPack 375`. -/
theorem entries0375_eq : rowPack 375 = entries0375 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
