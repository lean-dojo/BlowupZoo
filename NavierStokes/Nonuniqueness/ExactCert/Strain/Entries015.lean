/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests006

/-!
# The rows 120 to 127 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `120` to `127` of the mesh `β_j = j π / 2820`?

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

* `entries0120` to `entries0127` (one example, the November profile): the stored
  numbers.
* `entries0120_eq` to `entries0127_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `120` of the mesh, as the kernel computes them. -/
noncomputable def entries0120 : ℕ := kernel_nat% (rowPack 120)

/-- The stored number is `rowPack 120`. -/
theorem entries0120_eq : rowPack 120 = entries0120 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `121` of the mesh, as the kernel computes them. -/
noncomputable def entries0121 : ℕ := kernel_nat% (rowPack 121)

/-- The stored number is `rowPack 121`. -/
theorem entries0121_eq : rowPack 121 = entries0121 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `122` of the mesh, as the kernel computes them. -/
noncomputable def entries0122 : ℕ := kernel_nat% (rowPack 122)

/-- The stored number is `rowPack 122`. -/
theorem entries0122_eq : rowPack 122 = entries0122 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `123` of the mesh, as the kernel computes them. -/
noncomputable def entries0123 : ℕ := kernel_nat% (rowPack 123)

/-- The stored number is `rowPack 123`. -/
theorem entries0123_eq : rowPack 123 = entries0123 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `124` of the mesh, as the kernel computes them. -/
noncomputable def entries0124 : ℕ := kernel_nat% (rowPack 124)

/-- The stored number is `rowPack 124`. -/
theorem entries0124_eq : rowPack 124 = entries0124 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `125` of the mesh, as the kernel computes them. -/
noncomputable def entries0125 : ℕ := kernel_nat% (rowPack 125)

/-- The stored number is `rowPack 125`. -/
theorem entries0125_eq : rowPack 125 = entries0125 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `126` of the mesh, as the kernel computes them. -/
noncomputable def entries0126 : ℕ := kernel_nat% (rowPack 126)

/-- The stored number is `rowPack 126`. -/
theorem entries0126_eq : rowPack 126 = entries0126 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `127` of the mesh, as the kernel computes them. -/
noncomputable def entries0127 : ℕ := kernel_nat% (rowPack 127)

/-- The stored number is `rowPack 127`. -/
theorem entries0127_eq : rowPack 127 = entries0127 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
