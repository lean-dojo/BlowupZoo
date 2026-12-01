/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests025

/-!
# The rows 272 to 279 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `272` to `279` of the mesh `β_j = j π / 2820`?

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

* `entries0272` to `entries0279` (one example, the November profile): the stored
  numbers.
* `entries0272_eq` to `entries0279_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `272` of the mesh, as the kernel computes them. -/
noncomputable def entries0272 : ℕ := kernel_nat% (rowPack 272)

/-- The stored number is `rowPack 272`. -/
theorem entries0272_eq : rowPack 272 = entries0272 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `273` of the mesh, as the kernel computes them. -/
noncomputable def entries0273 : ℕ := kernel_nat% (rowPack 273)

/-- The stored number is `rowPack 273`. -/
theorem entries0273_eq : rowPack 273 = entries0273 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `274` of the mesh, as the kernel computes them. -/
noncomputable def entries0274 : ℕ := kernel_nat% (rowPack 274)

/-- The stored number is `rowPack 274`. -/
theorem entries0274_eq : rowPack 274 = entries0274 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `275` of the mesh, as the kernel computes them. -/
noncomputable def entries0275 : ℕ := kernel_nat% (rowPack 275)

/-- The stored number is `rowPack 275`. -/
theorem entries0275_eq : rowPack 275 = entries0275 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `276` of the mesh, as the kernel computes them. -/
noncomputable def entries0276 : ℕ := kernel_nat% (rowPack 276)

/-- The stored number is `rowPack 276`. -/
theorem entries0276_eq : rowPack 276 = entries0276 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `277` of the mesh, as the kernel computes them. -/
noncomputable def entries0277 : ℕ := kernel_nat% (rowPack 277)

/-- The stored number is `rowPack 277`. -/
theorem entries0277_eq : rowPack 277 = entries0277 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `278` of the mesh, as the kernel computes them. -/
noncomputable def entries0278 : ℕ := kernel_nat% (rowPack 278)

/-- The stored number is `rowPack 278`. -/
theorem entries0278_eq : rowPack 278 = entries0278 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `279` of the mesh, as the kernel computes them. -/
noncomputable def entries0279 : ℕ := kernel_nat% (rowPack 279)

/-- The stored number is `rowPack 279`. -/
theorem entries0279_eq : rowPack 279 = entries0279 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
