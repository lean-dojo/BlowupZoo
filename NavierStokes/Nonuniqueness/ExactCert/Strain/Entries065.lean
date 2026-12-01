/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests056

/-!
# The rows 520 to 527 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `520` to `527` of the mesh `β_j = j π / 2820`?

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

* `entries0520` to `entries0527` (one example, the November profile): the stored
  numbers.
* `entries0520_eq` to `entries0527_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `520` of the mesh, as the kernel computes them. -/
noncomputable def entries0520 : ℕ := kernel_nat% (rowPack 520)

/-- The stored number is `rowPack 520`. -/
theorem entries0520_eq : rowPack 520 = entries0520 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `521` of the mesh, as the kernel computes them. -/
noncomputable def entries0521 : ℕ := kernel_nat% (rowPack 521)

/-- The stored number is `rowPack 521`. -/
theorem entries0521_eq : rowPack 521 = entries0521 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `522` of the mesh, as the kernel computes them. -/
noncomputable def entries0522 : ℕ := kernel_nat% (rowPack 522)

/-- The stored number is `rowPack 522`. -/
theorem entries0522_eq : rowPack 522 = entries0522 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `523` of the mesh, as the kernel computes them. -/
noncomputable def entries0523 : ℕ := kernel_nat% (rowPack 523)

/-- The stored number is `rowPack 523`. -/
theorem entries0523_eq : rowPack 523 = entries0523 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `524` of the mesh, as the kernel computes them. -/
noncomputable def entries0524 : ℕ := kernel_nat% (rowPack 524)

/-- The stored number is `rowPack 524`. -/
theorem entries0524_eq : rowPack 524 = entries0524 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `525` of the mesh, as the kernel computes them. -/
noncomputable def entries0525 : ℕ := kernel_nat% (rowPack 525)

/-- The stored number is `rowPack 525`. -/
theorem entries0525_eq : rowPack 525 = entries0525 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `526` of the mesh, as the kernel computes them. -/
noncomputable def entries0526 : ℕ := kernel_nat% (rowPack 526)

/-- The stored number is `rowPack 526`. -/
theorem entries0526_eq : rowPack 526 = entries0526 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `527` of the mesh, as the kernel computes them. -/
noncomputable def entries0527 : ℕ := kernel_nat% (rowPack 527)

/-- The stored number is `rowPack 527`. -/
theorem entries0527_eq : rowPack 527 = entries0527 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
