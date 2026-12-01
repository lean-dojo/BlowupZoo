/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests074

/-!
# The rows 664 to 671 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `664` to `671` of the mesh `β_j = j π / 2820`?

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

* `entries0664` to `entries0671` (one example, the November profile): the stored
  numbers.
* `entries0664_eq` to `entries0671_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `664` of the mesh, as the kernel computes them. -/
noncomputable def entries0664 : ℕ := kernel_nat% (rowPack 664)

/-- The stored number is `rowPack 664`. -/
theorem entries0664_eq : rowPack 664 = entries0664 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `665` of the mesh, as the kernel computes them. -/
noncomputable def entries0665 : ℕ := kernel_nat% (rowPack 665)

/-- The stored number is `rowPack 665`. -/
theorem entries0665_eq : rowPack 665 = entries0665 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `666` of the mesh, as the kernel computes them. -/
noncomputable def entries0666 : ℕ := kernel_nat% (rowPack 666)

/-- The stored number is `rowPack 666`. -/
theorem entries0666_eq : rowPack 666 = entries0666 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `667` of the mesh, as the kernel computes them. -/
noncomputable def entries0667 : ℕ := kernel_nat% (rowPack 667)

/-- The stored number is `rowPack 667`. -/
theorem entries0667_eq : rowPack 667 = entries0667 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `668` of the mesh, as the kernel computes them. -/
noncomputable def entries0668 : ℕ := kernel_nat% (rowPack 668)

/-- The stored number is `rowPack 668`. -/
theorem entries0668_eq : rowPack 668 = entries0668 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `669` of the mesh, as the kernel computes them. -/
noncomputable def entries0669 : ℕ := kernel_nat% (rowPack 669)

/-- The stored number is `rowPack 669`. -/
theorem entries0669_eq : rowPack 669 = entries0669 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `670` of the mesh, as the kernel computes them. -/
noncomputable def entries0670 : ℕ := kernel_nat% (rowPack 670)

/-- The stored number is `rowPack 670`. -/
theorem entries0670_eq : rowPack 670 = entries0670 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `671` of the mesh, as the kernel computes them. -/
noncomputable def entries0671 : ℕ := kernel_nat% (rowPack 671)

/-- The stored number is `rowPack 671`. -/
theorem entries0671_eq : rowPack 671 = entries0671 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
