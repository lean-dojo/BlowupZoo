/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests063

/-!
# The rows 576 to 583 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `576` to `583` of the mesh `β_j = j π / 2820`?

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

* `entries0576` to `entries0583` (one example, the November profile): the stored
  numbers.
* `entries0576_eq` to `entries0583_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `576` of the mesh, as the kernel computes them. -/
noncomputable def entries0576 : ℕ := kernel_nat% (rowPack 576)

/-- The stored number is `rowPack 576`. -/
theorem entries0576_eq : rowPack 576 = entries0576 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `577` of the mesh, as the kernel computes them. -/
noncomputable def entries0577 : ℕ := kernel_nat% (rowPack 577)

/-- The stored number is `rowPack 577`. -/
theorem entries0577_eq : rowPack 577 = entries0577 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `578` of the mesh, as the kernel computes them. -/
noncomputable def entries0578 : ℕ := kernel_nat% (rowPack 578)

/-- The stored number is `rowPack 578`. -/
theorem entries0578_eq : rowPack 578 = entries0578 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `579` of the mesh, as the kernel computes them. -/
noncomputable def entries0579 : ℕ := kernel_nat% (rowPack 579)

/-- The stored number is `rowPack 579`. -/
theorem entries0579_eq : rowPack 579 = entries0579 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `580` of the mesh, as the kernel computes them. -/
noncomputable def entries0580 : ℕ := kernel_nat% (rowPack 580)

/-- The stored number is `rowPack 580`. -/
theorem entries0580_eq : rowPack 580 = entries0580 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `581` of the mesh, as the kernel computes them. -/
noncomputable def entries0581 : ℕ := kernel_nat% (rowPack 581)

/-- The stored number is `rowPack 581`. -/
theorem entries0581_eq : rowPack 581 = entries0581 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `582` of the mesh, as the kernel computes them. -/
noncomputable def entries0582 : ℕ := kernel_nat% (rowPack 582)

/-- The stored number is `rowPack 582`. -/
theorem entries0582_eq : rowPack 582 = entries0582 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `583` of the mesh, as the kernel computes them. -/
noncomputable def entries0583 : ℕ := kernel_nat% (rowPack 583)

/-- The stored number is `rowPack 583`. -/
theorem entries0583_eq : rowPack 583 = entries0583 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
