/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests128

/-!
# The rows 1096 to 1103 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1096` to `1103` of the mesh `β_j = j π / 2820`?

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

* `entries1096` to `entries1103` (one example, the November profile): the stored
  numbers.
* `entries1096_eq` to `entries1103_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1096` of the mesh, as the kernel computes them. -/
noncomputable def entries1096 : ℕ := kernel_nat% (rowPack 1096)

/-- The stored number is `rowPack 1096`. -/
theorem entries1096_eq : rowPack 1096 = entries1096 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1097` of the mesh, as the kernel computes them. -/
noncomputable def entries1097 : ℕ := kernel_nat% (rowPack 1097)

/-- The stored number is `rowPack 1097`. -/
theorem entries1097_eq : rowPack 1097 = entries1097 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1098` of the mesh, as the kernel computes them. -/
noncomputable def entries1098 : ℕ := kernel_nat% (rowPack 1098)

/-- The stored number is `rowPack 1098`. -/
theorem entries1098_eq : rowPack 1098 = entries1098 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1099` of the mesh, as the kernel computes them. -/
noncomputable def entries1099 : ℕ := kernel_nat% (rowPack 1099)

/-- The stored number is `rowPack 1099`. -/
theorem entries1099_eq : rowPack 1099 = entries1099 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1100` of the mesh, as the kernel computes them. -/
noncomputable def entries1100 : ℕ := kernel_nat% (rowPack 1100)

/-- The stored number is `rowPack 1100`. -/
theorem entries1100_eq : rowPack 1100 = entries1100 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1101` of the mesh, as the kernel computes them. -/
noncomputable def entries1101 : ℕ := kernel_nat% (rowPack 1101)

/-- The stored number is `rowPack 1101`. -/
theorem entries1101_eq : rowPack 1101 = entries1101 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1102` of the mesh, as the kernel computes them. -/
noncomputable def entries1102 : ℕ := kernel_nat% (rowPack 1102)

/-- The stored number is `rowPack 1102`. -/
theorem entries1102_eq : rowPack 1102 = entries1102 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1103` of the mesh, as the kernel computes them. -/
noncomputable def entries1103 : ℕ := kernel_nat% (rowPack 1103)

/-- The stored number is `rowPack 1103`. -/
theorem entries1103_eq : rowPack 1103 = entries1103 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
