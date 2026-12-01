/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests092

/-!
# The rows 808 to 815 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `808` to `815` of the mesh `β_j = j π / 2820`?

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

* `entries0808` to `entries0815` (one example, the November profile): the stored
  numbers.
* `entries0808_eq` to `entries0815_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `808` of the mesh, as the kernel computes them. -/
noncomputable def entries0808 : ℕ := kernel_nat% (rowPack 808)

/-- The stored number is `rowPack 808`. -/
theorem entries0808_eq : rowPack 808 = entries0808 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `809` of the mesh, as the kernel computes them. -/
noncomputable def entries0809 : ℕ := kernel_nat% (rowPack 809)

/-- The stored number is `rowPack 809`. -/
theorem entries0809_eq : rowPack 809 = entries0809 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `810` of the mesh, as the kernel computes them. -/
noncomputable def entries0810 : ℕ := kernel_nat% (rowPack 810)

/-- The stored number is `rowPack 810`. -/
theorem entries0810_eq : rowPack 810 = entries0810 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `811` of the mesh, as the kernel computes them. -/
noncomputable def entries0811 : ℕ := kernel_nat% (rowPack 811)

/-- The stored number is `rowPack 811`. -/
theorem entries0811_eq : rowPack 811 = entries0811 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `812` of the mesh, as the kernel computes them. -/
noncomputable def entries0812 : ℕ := kernel_nat% (rowPack 812)

/-- The stored number is `rowPack 812`. -/
theorem entries0812_eq : rowPack 812 = entries0812 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `813` of the mesh, as the kernel computes them. -/
noncomputable def entries0813 : ℕ := kernel_nat% (rowPack 813)

/-- The stored number is `rowPack 813`. -/
theorem entries0813_eq : rowPack 813 = entries0813 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `814` of the mesh, as the kernel computes them. -/
noncomputable def entries0814 : ℕ := kernel_nat% (rowPack 814)

/-- The stored number is `rowPack 814`. -/
theorem entries0814_eq : rowPack 814 = entries0814 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `815` of the mesh, as the kernel computes them. -/
noncomputable def entries0815 : ℕ := kernel_nat% (rowPack 815)

/-- The stored number is `rowPack 815`. -/
theorem entries0815_eq : rowPack 815 = entries0815 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
