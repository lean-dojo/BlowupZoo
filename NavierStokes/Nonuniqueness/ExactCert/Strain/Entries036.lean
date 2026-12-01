/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests027

/-!
# The rows 288 to 295 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `288` to `295` of the mesh `β_j = j π / 2820`?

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

* `entries0288` to `entries0295` (one example, the November profile): the stored
  numbers.
* `entries0288_eq` to `entries0295_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `288` of the mesh, as the kernel computes them. -/
noncomputable def entries0288 : ℕ := kernel_nat% (rowPack 288)

/-- The stored number is `rowPack 288`. -/
theorem entries0288_eq : rowPack 288 = entries0288 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `289` of the mesh, as the kernel computes them. -/
noncomputable def entries0289 : ℕ := kernel_nat% (rowPack 289)

/-- The stored number is `rowPack 289`. -/
theorem entries0289_eq : rowPack 289 = entries0289 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `290` of the mesh, as the kernel computes them. -/
noncomputable def entries0290 : ℕ := kernel_nat% (rowPack 290)

/-- The stored number is `rowPack 290`. -/
theorem entries0290_eq : rowPack 290 = entries0290 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `291` of the mesh, as the kernel computes them. -/
noncomputable def entries0291 : ℕ := kernel_nat% (rowPack 291)

/-- The stored number is `rowPack 291`. -/
theorem entries0291_eq : rowPack 291 = entries0291 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `292` of the mesh, as the kernel computes them. -/
noncomputable def entries0292 : ℕ := kernel_nat% (rowPack 292)

/-- The stored number is `rowPack 292`. -/
theorem entries0292_eq : rowPack 292 = entries0292 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `293` of the mesh, as the kernel computes them. -/
noncomputable def entries0293 : ℕ := kernel_nat% (rowPack 293)

/-- The stored number is `rowPack 293`. -/
theorem entries0293_eq : rowPack 293 = entries0293 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `294` of the mesh, as the kernel computes them. -/
noncomputable def entries0294 : ℕ := kernel_nat% (rowPack 294)

/-- The stored number is `rowPack 294`. -/
theorem entries0294_eq : rowPack 294 = entries0294 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `295` of the mesh, as the kernel computes them. -/
noncomputable def entries0295 : ℕ := kernel_nat% (rowPack 295)

/-- The stored number is `rowPack 295`. -/
theorem entries0295_eq : rowPack 295 = entries0295 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
