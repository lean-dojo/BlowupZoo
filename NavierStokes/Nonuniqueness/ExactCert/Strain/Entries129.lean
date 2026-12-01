/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests120

/-!
# The rows 1032 to 1039 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1032` to `1039` of the mesh `β_j = j π / 2820`?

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

* `entries1032` to `entries1039` (one example, the November profile): the stored
  numbers.
* `entries1032_eq` to `entries1039_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1032` of the mesh, as the kernel computes them. -/
noncomputable def entries1032 : ℕ := kernel_nat% (rowPack 1032)

/-- The stored number is `rowPack 1032`. -/
theorem entries1032_eq : rowPack 1032 = entries1032 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1033` of the mesh, as the kernel computes them. -/
noncomputable def entries1033 : ℕ := kernel_nat% (rowPack 1033)

/-- The stored number is `rowPack 1033`. -/
theorem entries1033_eq : rowPack 1033 = entries1033 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1034` of the mesh, as the kernel computes them. -/
noncomputable def entries1034 : ℕ := kernel_nat% (rowPack 1034)

/-- The stored number is `rowPack 1034`. -/
theorem entries1034_eq : rowPack 1034 = entries1034 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1035` of the mesh, as the kernel computes them. -/
noncomputable def entries1035 : ℕ := kernel_nat% (rowPack 1035)

/-- The stored number is `rowPack 1035`. -/
theorem entries1035_eq : rowPack 1035 = entries1035 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1036` of the mesh, as the kernel computes them. -/
noncomputable def entries1036 : ℕ := kernel_nat% (rowPack 1036)

/-- The stored number is `rowPack 1036`. -/
theorem entries1036_eq : rowPack 1036 = entries1036 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1037` of the mesh, as the kernel computes them. -/
noncomputable def entries1037 : ℕ := kernel_nat% (rowPack 1037)

/-- The stored number is `rowPack 1037`. -/
theorem entries1037_eq : rowPack 1037 = entries1037 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1038` of the mesh, as the kernel computes them. -/
noncomputable def entries1038 : ℕ := kernel_nat% (rowPack 1038)

/-- The stored number is `rowPack 1038`. -/
theorem entries1038_eq : rowPack 1038 = entries1038 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1039` of the mesh, as the kernel computes them. -/
noncomputable def entries1039 : ℕ := kernel_nat% (rowPack 1039)

/-- The stored number is `rowPack 1039`. -/
theorem entries1039_eq : rowPack 1039 = entries1039 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
