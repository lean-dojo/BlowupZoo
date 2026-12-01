/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests028

/-!
# The rows 296 to 303 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `296` to `303` of the mesh `β_j = j π / 2820`?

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

* `entries0296` to `entries0303` (one example, the November profile): the stored
  numbers.
* `entries0296_eq` to `entries0303_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `296` of the mesh, as the kernel computes them. -/
noncomputable def entries0296 : ℕ := kernel_nat% (rowPack 296)

/-- The stored number is `rowPack 296`. -/
theorem entries0296_eq : rowPack 296 = entries0296 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `297` of the mesh, as the kernel computes them. -/
noncomputable def entries0297 : ℕ := kernel_nat% (rowPack 297)

/-- The stored number is `rowPack 297`. -/
theorem entries0297_eq : rowPack 297 = entries0297 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `298` of the mesh, as the kernel computes them. -/
noncomputable def entries0298 : ℕ := kernel_nat% (rowPack 298)

/-- The stored number is `rowPack 298`. -/
theorem entries0298_eq : rowPack 298 = entries0298 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `299` of the mesh, as the kernel computes them. -/
noncomputable def entries0299 : ℕ := kernel_nat% (rowPack 299)

/-- The stored number is `rowPack 299`. -/
theorem entries0299_eq : rowPack 299 = entries0299 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `300` of the mesh, as the kernel computes them. -/
noncomputable def entries0300 : ℕ := kernel_nat% (rowPack 300)

/-- The stored number is `rowPack 300`. -/
theorem entries0300_eq : rowPack 300 = entries0300 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `301` of the mesh, as the kernel computes them. -/
noncomputable def entries0301 : ℕ := kernel_nat% (rowPack 301)

/-- The stored number is `rowPack 301`. -/
theorem entries0301_eq : rowPack 301 = entries0301 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `302` of the mesh, as the kernel computes them. -/
noncomputable def entries0302 : ℕ := kernel_nat% (rowPack 302)

/-- The stored number is `rowPack 302`. -/
theorem entries0302_eq : rowPack 302 = entries0302 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `303` of the mesh, as the kernel computes them. -/
noncomputable def entries0303 : ℕ := kernel_nat% (rowPack 303)

/-- The stored number is `rowPack 303`. -/
theorem entries0303_eq : rowPack 303 = entries0303 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
