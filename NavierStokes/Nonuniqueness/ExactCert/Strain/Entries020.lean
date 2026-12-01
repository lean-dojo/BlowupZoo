/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests011

/-!
# The rows 160 to 167 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `160` to `167` of the mesh `β_j = j π / 2820`?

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

* `entries0160` to `entries0167` (one example, the November profile): the stored
  numbers.
* `entries0160_eq` to `entries0167_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `160` of the mesh, as the kernel computes them. -/
noncomputable def entries0160 : ℕ := kernel_nat% (rowPack 160)

/-- The stored number is `rowPack 160`. -/
theorem entries0160_eq : rowPack 160 = entries0160 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `161` of the mesh, as the kernel computes them. -/
noncomputable def entries0161 : ℕ := kernel_nat% (rowPack 161)

/-- The stored number is `rowPack 161`. -/
theorem entries0161_eq : rowPack 161 = entries0161 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `162` of the mesh, as the kernel computes them. -/
noncomputable def entries0162 : ℕ := kernel_nat% (rowPack 162)

/-- The stored number is `rowPack 162`. -/
theorem entries0162_eq : rowPack 162 = entries0162 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `163` of the mesh, as the kernel computes them. -/
noncomputable def entries0163 : ℕ := kernel_nat% (rowPack 163)

/-- The stored number is `rowPack 163`. -/
theorem entries0163_eq : rowPack 163 = entries0163 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `164` of the mesh, as the kernel computes them. -/
noncomputable def entries0164 : ℕ := kernel_nat% (rowPack 164)

/-- The stored number is `rowPack 164`. -/
theorem entries0164_eq : rowPack 164 = entries0164 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `165` of the mesh, as the kernel computes them. -/
noncomputable def entries0165 : ℕ := kernel_nat% (rowPack 165)

/-- The stored number is `rowPack 165`. -/
theorem entries0165_eq : rowPack 165 = entries0165 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `166` of the mesh, as the kernel computes them. -/
noncomputable def entries0166 : ℕ := kernel_nat% (rowPack 166)

/-- The stored number is `rowPack 166`. -/
theorem entries0166_eq : rowPack 166 = entries0166 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `167` of the mesh, as the kernel computes them. -/
noncomputable def entries0167 : ℕ := kernel_nat% (rowPack 167)

/-- The stored number is `rowPack 167`. -/
theorem entries0167_eq : rowPack 167 = entries0167 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
