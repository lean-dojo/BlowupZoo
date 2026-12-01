/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests124

/-!
# The rows 1064 to 1071 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1064` to `1071` of the mesh `β_j = j π / 2820`?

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

* `entries1064` to `entries1071` (one example, the November profile): the stored
  numbers.
* `entries1064_eq` to `entries1071_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1064` of the mesh, as the kernel computes them. -/
noncomputable def entries1064 : ℕ := kernel_nat% (rowPack 1064)

/-- The stored number is `rowPack 1064`. -/
theorem entries1064_eq : rowPack 1064 = entries1064 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1065` of the mesh, as the kernel computes them. -/
noncomputable def entries1065 : ℕ := kernel_nat% (rowPack 1065)

/-- The stored number is `rowPack 1065`. -/
theorem entries1065_eq : rowPack 1065 = entries1065 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1066` of the mesh, as the kernel computes them. -/
noncomputable def entries1066 : ℕ := kernel_nat% (rowPack 1066)

/-- The stored number is `rowPack 1066`. -/
theorem entries1066_eq : rowPack 1066 = entries1066 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1067` of the mesh, as the kernel computes them. -/
noncomputable def entries1067 : ℕ := kernel_nat% (rowPack 1067)

/-- The stored number is `rowPack 1067`. -/
theorem entries1067_eq : rowPack 1067 = entries1067 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1068` of the mesh, as the kernel computes them. -/
noncomputable def entries1068 : ℕ := kernel_nat% (rowPack 1068)

/-- The stored number is `rowPack 1068`. -/
theorem entries1068_eq : rowPack 1068 = entries1068 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1069` of the mesh, as the kernel computes them. -/
noncomputable def entries1069 : ℕ := kernel_nat% (rowPack 1069)

/-- The stored number is `rowPack 1069`. -/
theorem entries1069_eq : rowPack 1069 = entries1069 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1070` of the mesh, as the kernel computes them. -/
noncomputable def entries1070 : ℕ := kernel_nat% (rowPack 1070)

/-- The stored number is `rowPack 1070`. -/
theorem entries1070_eq : rowPack 1070 = entries1070 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1071` of the mesh, as the kernel computes them. -/
noncomputable def entries1071 : ℕ := kernel_nat% (rowPack 1071)

/-- The stored number is `rowPack 1071`. -/
theorem entries1071_eq : rowPack 1071 = entries1071 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
