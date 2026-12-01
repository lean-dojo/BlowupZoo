/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests029

/-!
# The rows 304 to 311 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `304` to `311` of the mesh `β_j = j π / 2820`?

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

* `entries0304` to `entries0311` (one example, the November profile): the stored
  numbers.
* `entries0304_eq` to `entries0311_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `304` of the mesh, as the kernel computes them. -/
noncomputable def entries0304 : ℕ := kernel_nat% (rowPack 304)

/-- The stored number is `rowPack 304`. -/
theorem entries0304_eq : rowPack 304 = entries0304 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `305` of the mesh, as the kernel computes them. -/
noncomputable def entries0305 : ℕ := kernel_nat% (rowPack 305)

/-- The stored number is `rowPack 305`. -/
theorem entries0305_eq : rowPack 305 = entries0305 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `306` of the mesh, as the kernel computes them. -/
noncomputable def entries0306 : ℕ := kernel_nat% (rowPack 306)

/-- The stored number is `rowPack 306`. -/
theorem entries0306_eq : rowPack 306 = entries0306 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `307` of the mesh, as the kernel computes them. -/
noncomputable def entries0307 : ℕ := kernel_nat% (rowPack 307)

/-- The stored number is `rowPack 307`. -/
theorem entries0307_eq : rowPack 307 = entries0307 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `308` of the mesh, as the kernel computes them. -/
noncomputable def entries0308 : ℕ := kernel_nat% (rowPack 308)

/-- The stored number is `rowPack 308`. -/
theorem entries0308_eq : rowPack 308 = entries0308 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `309` of the mesh, as the kernel computes them. -/
noncomputable def entries0309 : ℕ := kernel_nat% (rowPack 309)

/-- The stored number is `rowPack 309`. -/
theorem entries0309_eq : rowPack 309 = entries0309 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `310` of the mesh, as the kernel computes them. -/
noncomputable def entries0310 : ℕ := kernel_nat% (rowPack 310)

/-- The stored number is `rowPack 310`. -/
theorem entries0310_eq : rowPack 310 = entries0310 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `311` of the mesh, as the kernel computes them. -/
noncomputable def entries0311 : ℕ := kernel_nat% (rowPack 311)

/-- The stored number is `rowPack 311`. -/
theorem entries0311_eq : rowPack 311 = entries0311 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
