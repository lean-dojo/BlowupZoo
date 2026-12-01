/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests112

/-!
# The rows 968 to 975 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `968` to `975` of the mesh `β_j = j π / 2820`?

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

* `entries0968` to `entries0975` (one example, the November profile): the stored
  numbers.
* `entries0968_eq` to `entries0975_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `968` of the mesh, as the kernel computes them. -/
noncomputable def entries0968 : ℕ := kernel_nat% (rowPack 968)

/-- The stored number is `rowPack 968`. -/
theorem entries0968_eq : rowPack 968 = entries0968 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `969` of the mesh, as the kernel computes them. -/
noncomputable def entries0969 : ℕ := kernel_nat% (rowPack 969)

/-- The stored number is `rowPack 969`. -/
theorem entries0969_eq : rowPack 969 = entries0969 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `970` of the mesh, as the kernel computes them. -/
noncomputable def entries0970 : ℕ := kernel_nat% (rowPack 970)

/-- The stored number is `rowPack 970`. -/
theorem entries0970_eq : rowPack 970 = entries0970 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `971` of the mesh, as the kernel computes them. -/
noncomputable def entries0971 : ℕ := kernel_nat% (rowPack 971)

/-- The stored number is `rowPack 971`. -/
theorem entries0971_eq : rowPack 971 = entries0971 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `972` of the mesh, as the kernel computes them. -/
noncomputable def entries0972 : ℕ := kernel_nat% (rowPack 972)

/-- The stored number is `rowPack 972`. -/
theorem entries0972_eq : rowPack 972 = entries0972 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `973` of the mesh, as the kernel computes them. -/
noncomputable def entries0973 : ℕ := kernel_nat% (rowPack 973)

/-- The stored number is `rowPack 973`. -/
theorem entries0973_eq : rowPack 973 = entries0973 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `974` of the mesh, as the kernel computes them. -/
noncomputable def entries0974 : ℕ := kernel_nat% (rowPack 974)

/-- The stored number is `rowPack 974`. -/
theorem entries0974_eq : rowPack 974 = entries0974 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `975` of the mesh, as the kernel computes them. -/
noncomputable def entries0975 : ℕ := kernel_nat% (rowPack 975)

/-- The stored number is `rowPack 975`. -/
theorem entries0975_eq : rowPack 975 = entries0975 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
