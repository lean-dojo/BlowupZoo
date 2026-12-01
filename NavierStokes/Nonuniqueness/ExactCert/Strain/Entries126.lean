/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests117

/-!
# The rows 1008 to 1015 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1008` to `1015` of the mesh `β_j = j π / 2820`?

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

* `entries1008` to `entries1015` (one example, the November profile): the stored
  numbers.
* `entries1008_eq` to `entries1015_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1008` of the mesh, as the kernel computes them. -/
noncomputable def entries1008 : ℕ := kernel_nat% (rowPack 1008)

/-- The stored number is `rowPack 1008`. -/
theorem entries1008_eq : rowPack 1008 = entries1008 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1009` of the mesh, as the kernel computes them. -/
noncomputable def entries1009 : ℕ := kernel_nat% (rowPack 1009)

/-- The stored number is `rowPack 1009`. -/
theorem entries1009_eq : rowPack 1009 = entries1009 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1010` of the mesh, as the kernel computes them. -/
noncomputable def entries1010 : ℕ := kernel_nat% (rowPack 1010)

/-- The stored number is `rowPack 1010`. -/
theorem entries1010_eq : rowPack 1010 = entries1010 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1011` of the mesh, as the kernel computes them. -/
noncomputable def entries1011 : ℕ := kernel_nat% (rowPack 1011)

/-- The stored number is `rowPack 1011`. -/
theorem entries1011_eq : rowPack 1011 = entries1011 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1012` of the mesh, as the kernel computes them. -/
noncomputable def entries1012 : ℕ := kernel_nat% (rowPack 1012)

/-- The stored number is `rowPack 1012`. -/
theorem entries1012_eq : rowPack 1012 = entries1012 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1013` of the mesh, as the kernel computes them. -/
noncomputable def entries1013 : ℕ := kernel_nat% (rowPack 1013)

/-- The stored number is `rowPack 1013`. -/
theorem entries1013_eq : rowPack 1013 = entries1013 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1014` of the mesh, as the kernel computes them. -/
noncomputable def entries1014 : ℕ := kernel_nat% (rowPack 1014)

/-- The stored number is `rowPack 1014`. -/
theorem entries1014_eq : rowPack 1014 = entries1014 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1015` of the mesh, as the kernel computes them. -/
noncomputable def entries1015 : ℕ := kernel_nat% (rowPack 1015)

/-- The stored number is `rowPack 1015`. -/
theorem entries1015_eq : rowPack 1015 = entries1015 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
