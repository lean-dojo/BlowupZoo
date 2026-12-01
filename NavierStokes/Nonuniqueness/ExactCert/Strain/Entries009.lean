/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests000

/-!
# The rows 72 to 79 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `72` to `79` of the mesh `β_j = j π / 2820`?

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

* `entries0072` to `entries0079` (one example, the November profile): the stored
  numbers.
* `entries0072_eq` to `entries0079_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `72` of the mesh, as the kernel computes them. -/
noncomputable def entries0072 : ℕ := kernel_nat% (rowPack 72)

/-- The stored number is `rowPack 72`. -/
theorem entries0072_eq : rowPack 72 = entries0072 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `73` of the mesh, as the kernel computes them. -/
noncomputable def entries0073 : ℕ := kernel_nat% (rowPack 73)

/-- The stored number is `rowPack 73`. -/
theorem entries0073_eq : rowPack 73 = entries0073 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `74` of the mesh, as the kernel computes them. -/
noncomputable def entries0074 : ℕ := kernel_nat% (rowPack 74)

/-- The stored number is `rowPack 74`. -/
theorem entries0074_eq : rowPack 74 = entries0074 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `75` of the mesh, as the kernel computes them. -/
noncomputable def entries0075 : ℕ := kernel_nat% (rowPack 75)

/-- The stored number is `rowPack 75`. -/
theorem entries0075_eq : rowPack 75 = entries0075 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `76` of the mesh, as the kernel computes them. -/
noncomputable def entries0076 : ℕ := kernel_nat% (rowPack 76)

/-- The stored number is `rowPack 76`. -/
theorem entries0076_eq : rowPack 76 = entries0076 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `77` of the mesh, as the kernel computes them. -/
noncomputable def entries0077 : ℕ := kernel_nat% (rowPack 77)

/-- The stored number is `rowPack 77`. -/
theorem entries0077_eq : rowPack 77 = entries0077 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `78` of the mesh, as the kernel computes them. -/
noncomputable def entries0078 : ℕ := kernel_nat% (rowPack 78)

/-- The stored number is `rowPack 78`. -/
theorem entries0078_eq : rowPack 78 = entries0078 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `79` of the mesh, as the kernel computes them. -/
noncomputable def entries0079 : ℕ := kernel_nat% (rowPack 79)

/-- The stored number is `rowPack 79`. -/
theorem entries0079_eq : rowPack 79 = entries0079 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
