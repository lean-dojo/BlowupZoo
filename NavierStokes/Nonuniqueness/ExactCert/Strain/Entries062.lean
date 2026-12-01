/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests053

/-!
# The rows 496 to 503 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `496` to `503` of the mesh `β_j = j π / 2820`?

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

* `entries0496` to `entries0503` (one example, the November profile): the stored
  numbers.
* `entries0496_eq` to `entries0503_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `496` of the mesh, as the kernel computes them. -/
noncomputable def entries0496 : ℕ := kernel_nat% (rowPack 496)

/-- The stored number is `rowPack 496`. -/
theorem entries0496_eq : rowPack 496 = entries0496 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `497` of the mesh, as the kernel computes them. -/
noncomputable def entries0497 : ℕ := kernel_nat% (rowPack 497)

/-- The stored number is `rowPack 497`. -/
theorem entries0497_eq : rowPack 497 = entries0497 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `498` of the mesh, as the kernel computes them. -/
noncomputable def entries0498 : ℕ := kernel_nat% (rowPack 498)

/-- The stored number is `rowPack 498`. -/
theorem entries0498_eq : rowPack 498 = entries0498 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `499` of the mesh, as the kernel computes them. -/
noncomputable def entries0499 : ℕ := kernel_nat% (rowPack 499)

/-- The stored number is `rowPack 499`. -/
theorem entries0499_eq : rowPack 499 = entries0499 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `500` of the mesh, as the kernel computes them. -/
noncomputable def entries0500 : ℕ := kernel_nat% (rowPack 500)

/-- The stored number is `rowPack 500`. -/
theorem entries0500_eq : rowPack 500 = entries0500 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `501` of the mesh, as the kernel computes them. -/
noncomputable def entries0501 : ℕ := kernel_nat% (rowPack 501)

/-- The stored number is `rowPack 501`. -/
theorem entries0501_eq : rowPack 501 = entries0501 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `502` of the mesh, as the kernel computes them. -/
noncomputable def entries0502 : ℕ := kernel_nat% (rowPack 502)

/-- The stored number is `rowPack 502`. -/
theorem entries0502_eq : rowPack 502 = entries0502 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `503` of the mesh, as the kernel computes them. -/
noncomputable def entries0503 : ℕ := kernel_nat% (rowPack 503)

/-- The stored number is `rowPack 503`. -/
theorem entries0503_eq : rowPack 503 = entries0503 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
