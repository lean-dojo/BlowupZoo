/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests039

/-!
# The rows 384 to 391 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `384` to `391` of the mesh `β_j = j π / 2820`?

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

* `entries0384` to `entries0391` (one example, the November profile): the stored
  numbers.
* `entries0384_eq` to `entries0391_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `384` of the mesh, as the kernel computes them. -/
noncomputable def entries0384 : ℕ := kernel_nat% (rowPack 384)

/-- The stored number is `rowPack 384`. -/
theorem entries0384_eq : rowPack 384 = entries0384 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `385` of the mesh, as the kernel computes them. -/
noncomputable def entries0385 : ℕ := kernel_nat% (rowPack 385)

/-- The stored number is `rowPack 385`. -/
theorem entries0385_eq : rowPack 385 = entries0385 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `386` of the mesh, as the kernel computes them. -/
noncomputable def entries0386 : ℕ := kernel_nat% (rowPack 386)

/-- The stored number is `rowPack 386`. -/
theorem entries0386_eq : rowPack 386 = entries0386 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `387` of the mesh, as the kernel computes them. -/
noncomputable def entries0387 : ℕ := kernel_nat% (rowPack 387)

/-- The stored number is `rowPack 387`. -/
theorem entries0387_eq : rowPack 387 = entries0387 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `388` of the mesh, as the kernel computes them. -/
noncomputable def entries0388 : ℕ := kernel_nat% (rowPack 388)

/-- The stored number is `rowPack 388`. -/
theorem entries0388_eq : rowPack 388 = entries0388 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `389` of the mesh, as the kernel computes them. -/
noncomputable def entries0389 : ℕ := kernel_nat% (rowPack 389)

/-- The stored number is `rowPack 389`. -/
theorem entries0389_eq : rowPack 389 = entries0389 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `390` of the mesh, as the kernel computes them. -/
noncomputable def entries0390 : ℕ := kernel_nat% (rowPack 390)

/-- The stored number is `rowPack 390`. -/
theorem entries0390_eq : rowPack 390 = entries0390 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `391` of the mesh, as the kernel computes them. -/
noncomputable def entries0391 : ℕ := kernel_nat% (rowPack 391)

/-- The stored number is `rowPack 391`. -/
theorem entries0391_eq : rowPack 391 = entries0391 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
