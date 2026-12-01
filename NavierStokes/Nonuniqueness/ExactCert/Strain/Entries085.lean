/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests076

/-!
# The rows 680 to 687 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `680` to `687` of the mesh `β_j = j π / 2820`?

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

* `entries0680` to `entries0687` (one example, the November profile): the stored
  numbers.
* `entries0680_eq` to `entries0687_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `680` of the mesh, as the kernel computes them. -/
noncomputable def entries0680 : ℕ := kernel_nat% (rowPack 680)

/-- The stored number is `rowPack 680`. -/
theorem entries0680_eq : rowPack 680 = entries0680 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `681` of the mesh, as the kernel computes them. -/
noncomputable def entries0681 : ℕ := kernel_nat% (rowPack 681)

/-- The stored number is `rowPack 681`. -/
theorem entries0681_eq : rowPack 681 = entries0681 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `682` of the mesh, as the kernel computes them. -/
noncomputable def entries0682 : ℕ := kernel_nat% (rowPack 682)

/-- The stored number is `rowPack 682`. -/
theorem entries0682_eq : rowPack 682 = entries0682 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `683` of the mesh, as the kernel computes them. -/
noncomputable def entries0683 : ℕ := kernel_nat% (rowPack 683)

/-- The stored number is `rowPack 683`. -/
theorem entries0683_eq : rowPack 683 = entries0683 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `684` of the mesh, as the kernel computes them. -/
noncomputable def entries0684 : ℕ := kernel_nat% (rowPack 684)

/-- The stored number is `rowPack 684`. -/
theorem entries0684_eq : rowPack 684 = entries0684 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `685` of the mesh, as the kernel computes them. -/
noncomputable def entries0685 : ℕ := kernel_nat% (rowPack 685)

/-- The stored number is `rowPack 685`. -/
theorem entries0685_eq : rowPack 685 = entries0685 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `686` of the mesh, as the kernel computes them. -/
noncomputable def entries0686 : ℕ := kernel_nat% (rowPack 686)

/-- The stored number is `rowPack 686`. -/
theorem entries0686_eq : rowPack 686 = entries0686 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `687` of the mesh, as the kernel computes them. -/
noncomputable def entries0687 : ℕ := kernel_nat% (rowPack 687)

/-- The stored number is `rowPack 687`. -/
theorem entries0687_eq : rowPack 687 = entries0687 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
