/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests022

/-!
# The rows 248 to 255 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `248` to `255` of the mesh `β_j = j π / 2820`?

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

* `entries0248` to `entries0255` (one example, the November profile): the stored
  numbers.
* `entries0248_eq` to `entries0255_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `248` of the mesh, as the kernel computes them. -/
noncomputable def entries0248 : ℕ := kernel_nat% (rowPack 248)

/-- The stored number is `rowPack 248`. -/
theorem entries0248_eq : rowPack 248 = entries0248 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `249` of the mesh, as the kernel computes them. -/
noncomputable def entries0249 : ℕ := kernel_nat% (rowPack 249)

/-- The stored number is `rowPack 249`. -/
theorem entries0249_eq : rowPack 249 = entries0249 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `250` of the mesh, as the kernel computes them. -/
noncomputable def entries0250 : ℕ := kernel_nat% (rowPack 250)

/-- The stored number is `rowPack 250`. -/
theorem entries0250_eq : rowPack 250 = entries0250 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `251` of the mesh, as the kernel computes them. -/
noncomputable def entries0251 : ℕ := kernel_nat% (rowPack 251)

/-- The stored number is `rowPack 251`. -/
theorem entries0251_eq : rowPack 251 = entries0251 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `252` of the mesh, as the kernel computes them. -/
noncomputable def entries0252 : ℕ := kernel_nat% (rowPack 252)

/-- The stored number is `rowPack 252`. -/
theorem entries0252_eq : rowPack 252 = entries0252 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `253` of the mesh, as the kernel computes them. -/
noncomputable def entries0253 : ℕ := kernel_nat% (rowPack 253)

/-- The stored number is `rowPack 253`. -/
theorem entries0253_eq : rowPack 253 = entries0253 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `254` of the mesh, as the kernel computes them. -/
noncomputable def entries0254 : ℕ := kernel_nat% (rowPack 254)

/-- The stored number is `rowPack 254`. -/
theorem entries0254_eq : rowPack 254 = entries0254 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `255` of the mesh, as the kernel computes them. -/
noncomputable def entries0255 : ℕ := kernel_nat% (rowPack 255)

/-- The stored number is `rowPack 255`. -/
theorem entries0255_eq : rowPack 255 = entries0255 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
