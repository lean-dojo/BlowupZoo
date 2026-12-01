/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests058

/-!
# The rows 536 to 543 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `536` to `543` of the mesh `β_j = j π / 2820`?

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

* `entries0536` to `entries0543` (one example, the November profile): the stored
  numbers.
* `entries0536_eq` to `entries0543_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `536` of the mesh, as the kernel computes them. -/
noncomputable def entries0536 : ℕ := kernel_nat% (rowPack 536)

/-- The stored number is `rowPack 536`. -/
theorem entries0536_eq : rowPack 536 = entries0536 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `537` of the mesh, as the kernel computes them. -/
noncomputable def entries0537 : ℕ := kernel_nat% (rowPack 537)

/-- The stored number is `rowPack 537`. -/
theorem entries0537_eq : rowPack 537 = entries0537 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `538` of the mesh, as the kernel computes them. -/
noncomputable def entries0538 : ℕ := kernel_nat% (rowPack 538)

/-- The stored number is `rowPack 538`. -/
theorem entries0538_eq : rowPack 538 = entries0538 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `539` of the mesh, as the kernel computes them. -/
noncomputable def entries0539 : ℕ := kernel_nat% (rowPack 539)

/-- The stored number is `rowPack 539`. -/
theorem entries0539_eq : rowPack 539 = entries0539 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `540` of the mesh, as the kernel computes them. -/
noncomputable def entries0540 : ℕ := kernel_nat% (rowPack 540)

/-- The stored number is `rowPack 540`. -/
theorem entries0540_eq : rowPack 540 = entries0540 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `541` of the mesh, as the kernel computes them. -/
noncomputable def entries0541 : ℕ := kernel_nat% (rowPack 541)

/-- The stored number is `rowPack 541`. -/
theorem entries0541_eq : rowPack 541 = entries0541 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `542` of the mesh, as the kernel computes them. -/
noncomputable def entries0542 : ℕ := kernel_nat% (rowPack 542)

/-- The stored number is `rowPack 542`. -/
theorem entries0542_eq : rowPack 542 = entries0542 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `543` of the mesh, as the kernel computes them. -/
noncomputable def entries0543 : ℕ := kernel_nat% (rowPack 543)

/-- The stored number is `rowPack 543`. -/
theorem entries0543_eq : rowPack 543 = entries0543 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
