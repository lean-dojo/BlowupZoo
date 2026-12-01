/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests003

/-!
# The rows 96 to 103 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `96` to `103` of the mesh `β_j = j π / 2820`?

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

* `entries0096` to `entries0103` (one example, the November profile): the stored
  numbers.
* `entries0096_eq` to `entries0103_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `96` of the mesh, as the kernel computes them. -/
noncomputable def entries0096 : ℕ := kernel_nat% (rowPack 96)

/-- The stored number is `rowPack 96`. -/
theorem entries0096_eq : rowPack 96 = entries0096 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `97` of the mesh, as the kernel computes them. -/
noncomputable def entries0097 : ℕ := kernel_nat% (rowPack 97)

/-- The stored number is `rowPack 97`. -/
theorem entries0097_eq : rowPack 97 = entries0097 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `98` of the mesh, as the kernel computes them. -/
noncomputable def entries0098 : ℕ := kernel_nat% (rowPack 98)

/-- The stored number is `rowPack 98`. -/
theorem entries0098_eq : rowPack 98 = entries0098 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `99` of the mesh, as the kernel computes them. -/
noncomputable def entries0099 : ℕ := kernel_nat% (rowPack 99)

/-- The stored number is `rowPack 99`. -/
theorem entries0099_eq : rowPack 99 = entries0099 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `100` of the mesh, as the kernel computes them. -/
noncomputable def entries0100 : ℕ := kernel_nat% (rowPack 100)

/-- The stored number is `rowPack 100`. -/
theorem entries0100_eq : rowPack 100 = entries0100 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `101` of the mesh, as the kernel computes them. -/
noncomputable def entries0101 : ℕ := kernel_nat% (rowPack 101)

/-- The stored number is `rowPack 101`. -/
theorem entries0101_eq : rowPack 101 = entries0101 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `102` of the mesh, as the kernel computes them. -/
noncomputable def entries0102 : ℕ := kernel_nat% (rowPack 102)

/-- The stored number is `rowPack 102`. -/
theorem entries0102_eq : rowPack 102 = entries0102 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `103` of the mesh, as the kernel computes them. -/
noncomputable def entries0103 : ℕ := kernel_nat% (rowPack 103)

/-- The stored number is `rowPack 103`. -/
theorem entries0103_eq : rowPack 103 = entries0103 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
