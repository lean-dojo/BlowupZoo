/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests089

/-!
# The rows 784 to 791 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `784` to `791` of the mesh `β_j = j π / 2820`?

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

* `entries0784` to `entries0791` (one example, the November profile): the stored
  numbers.
* `entries0784_eq` to `entries0791_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `784` of the mesh, as the kernel computes them. -/
noncomputable def entries0784 : ℕ := kernel_nat% (rowPack 784)

/-- The stored number is `rowPack 784`. -/
theorem entries0784_eq : rowPack 784 = entries0784 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `785` of the mesh, as the kernel computes them. -/
noncomputable def entries0785 : ℕ := kernel_nat% (rowPack 785)

/-- The stored number is `rowPack 785`. -/
theorem entries0785_eq : rowPack 785 = entries0785 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `786` of the mesh, as the kernel computes them. -/
noncomputable def entries0786 : ℕ := kernel_nat% (rowPack 786)

/-- The stored number is `rowPack 786`. -/
theorem entries0786_eq : rowPack 786 = entries0786 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `787` of the mesh, as the kernel computes them. -/
noncomputable def entries0787 : ℕ := kernel_nat% (rowPack 787)

/-- The stored number is `rowPack 787`. -/
theorem entries0787_eq : rowPack 787 = entries0787 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `788` of the mesh, as the kernel computes them. -/
noncomputable def entries0788 : ℕ := kernel_nat% (rowPack 788)

/-- The stored number is `rowPack 788`. -/
theorem entries0788_eq : rowPack 788 = entries0788 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `789` of the mesh, as the kernel computes them. -/
noncomputable def entries0789 : ℕ := kernel_nat% (rowPack 789)

/-- The stored number is `rowPack 789`. -/
theorem entries0789_eq : rowPack 789 = entries0789 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `790` of the mesh, as the kernel computes them. -/
noncomputable def entries0790 : ℕ := kernel_nat% (rowPack 790)

/-- The stored number is `rowPack 790`. -/
theorem entries0790_eq : rowPack 790 = entries0790 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `791` of the mesh, as the kernel computes them. -/
noncomputable def entries0791 : ℕ := kernel_nat% (rowPack 791)

/-- The stored number is `rowPack 791`. -/
theorem entries0791_eq : rowPack 791 = entries0791 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
