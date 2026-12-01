/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests119

/-!
# The rows 1024 to 1031 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1024` to `1031` of the mesh `β_j = j π / 2820`?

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

* `entries1024` to `entries1031` (one example, the November profile): the stored
  numbers.
* `entries1024_eq` to `entries1031_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1024` of the mesh, as the kernel computes them. -/
noncomputable def entries1024 : ℕ := kernel_nat% (rowPack 1024)

/-- The stored number is `rowPack 1024`. -/
theorem entries1024_eq : rowPack 1024 = entries1024 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1025` of the mesh, as the kernel computes them. -/
noncomputable def entries1025 : ℕ := kernel_nat% (rowPack 1025)

/-- The stored number is `rowPack 1025`. -/
theorem entries1025_eq : rowPack 1025 = entries1025 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1026` of the mesh, as the kernel computes them. -/
noncomputable def entries1026 : ℕ := kernel_nat% (rowPack 1026)

/-- The stored number is `rowPack 1026`. -/
theorem entries1026_eq : rowPack 1026 = entries1026 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1027` of the mesh, as the kernel computes them. -/
noncomputable def entries1027 : ℕ := kernel_nat% (rowPack 1027)

/-- The stored number is `rowPack 1027`. -/
theorem entries1027_eq : rowPack 1027 = entries1027 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1028` of the mesh, as the kernel computes them. -/
noncomputable def entries1028 : ℕ := kernel_nat% (rowPack 1028)

/-- The stored number is `rowPack 1028`. -/
theorem entries1028_eq : rowPack 1028 = entries1028 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1029` of the mesh, as the kernel computes them. -/
noncomputable def entries1029 : ℕ := kernel_nat% (rowPack 1029)

/-- The stored number is `rowPack 1029`. -/
theorem entries1029_eq : rowPack 1029 = entries1029 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1030` of the mesh, as the kernel computes them. -/
noncomputable def entries1030 : ℕ := kernel_nat% (rowPack 1030)

/-- The stored number is `rowPack 1030`. -/
theorem entries1030_eq : rowPack 1030 = entries1030 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1031` of the mesh, as the kernel computes them. -/
noncomputable def entries1031 : ℕ := kernel_nat% (rowPack 1031)

/-- The stored number is `rowPack 1031`. -/
theorem entries1031_eq : rowPack 1031 = entries1031 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
