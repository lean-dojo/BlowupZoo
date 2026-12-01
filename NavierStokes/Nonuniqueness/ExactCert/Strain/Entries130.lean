/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests121

/-!
# The rows 1040 to 1047 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1040` to `1047` of the mesh `β_j = j π / 2820`?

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

* `entries1040` to `entries1047` (one example, the November profile): the stored
  numbers.
* `entries1040_eq` to `entries1047_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1040` of the mesh, as the kernel computes them. -/
noncomputable def entries1040 : ℕ := kernel_nat% (rowPack 1040)

/-- The stored number is `rowPack 1040`. -/
theorem entries1040_eq : rowPack 1040 = entries1040 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1041` of the mesh, as the kernel computes them. -/
noncomputable def entries1041 : ℕ := kernel_nat% (rowPack 1041)

/-- The stored number is `rowPack 1041`. -/
theorem entries1041_eq : rowPack 1041 = entries1041 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1042` of the mesh, as the kernel computes them. -/
noncomputable def entries1042 : ℕ := kernel_nat% (rowPack 1042)

/-- The stored number is `rowPack 1042`. -/
theorem entries1042_eq : rowPack 1042 = entries1042 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1043` of the mesh, as the kernel computes them. -/
noncomputable def entries1043 : ℕ := kernel_nat% (rowPack 1043)

/-- The stored number is `rowPack 1043`. -/
theorem entries1043_eq : rowPack 1043 = entries1043 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1044` of the mesh, as the kernel computes them. -/
noncomputable def entries1044 : ℕ := kernel_nat% (rowPack 1044)

/-- The stored number is `rowPack 1044`. -/
theorem entries1044_eq : rowPack 1044 = entries1044 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1045` of the mesh, as the kernel computes them. -/
noncomputable def entries1045 : ℕ := kernel_nat% (rowPack 1045)

/-- The stored number is `rowPack 1045`. -/
theorem entries1045_eq : rowPack 1045 = entries1045 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1046` of the mesh, as the kernel computes them. -/
noncomputable def entries1046 : ℕ := kernel_nat% (rowPack 1046)

/-- The stored number is `rowPack 1046`. -/
theorem entries1046_eq : rowPack 1046 = entries1046 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1047` of the mesh, as the kernel computes them. -/
noncomputable def entries1047 : ℕ := kernel_nat% (rowPack 1047)

/-- The stored number is `rowPack 1047`. -/
theorem entries1047_eq : rowPack 1047 = entries1047 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
