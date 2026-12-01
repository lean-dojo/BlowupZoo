/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests096

/-!
# The rows 840 to 847 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `840` to `847` of the mesh `β_j = j π / 2820`?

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

* `entries0840` to `entries0847` (one example, the November profile): the stored
  numbers.
* `entries0840_eq` to `entries0847_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `840` of the mesh, as the kernel computes them. -/
noncomputable def entries0840 : ℕ := kernel_nat% (rowPack 840)

/-- The stored number is `rowPack 840`. -/
theorem entries0840_eq : rowPack 840 = entries0840 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `841` of the mesh, as the kernel computes them. -/
noncomputable def entries0841 : ℕ := kernel_nat% (rowPack 841)

/-- The stored number is `rowPack 841`. -/
theorem entries0841_eq : rowPack 841 = entries0841 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `842` of the mesh, as the kernel computes them. -/
noncomputable def entries0842 : ℕ := kernel_nat% (rowPack 842)

/-- The stored number is `rowPack 842`. -/
theorem entries0842_eq : rowPack 842 = entries0842 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `843` of the mesh, as the kernel computes them. -/
noncomputable def entries0843 : ℕ := kernel_nat% (rowPack 843)

/-- The stored number is `rowPack 843`. -/
theorem entries0843_eq : rowPack 843 = entries0843 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `844` of the mesh, as the kernel computes them. -/
noncomputable def entries0844 : ℕ := kernel_nat% (rowPack 844)

/-- The stored number is `rowPack 844`. -/
theorem entries0844_eq : rowPack 844 = entries0844 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `845` of the mesh, as the kernel computes them. -/
noncomputable def entries0845 : ℕ := kernel_nat% (rowPack 845)

/-- The stored number is `rowPack 845`. -/
theorem entries0845_eq : rowPack 845 = entries0845 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `846` of the mesh, as the kernel computes them. -/
noncomputable def entries0846 : ℕ := kernel_nat% (rowPack 846)

/-- The stored number is `rowPack 846`. -/
theorem entries0846_eq : rowPack 846 = entries0846 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `847` of the mesh, as the kernel computes them. -/
noncomputable def entries0847 : ℕ := kernel_nat% (rowPack 847)

/-- The stored number is `rowPack 847`. -/
theorem entries0847_eq : rowPack 847 = entries0847 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
