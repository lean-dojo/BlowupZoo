/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests048

/-!
# The rows 456 to 463 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `456` to `463` of the mesh `β_j = j π / 2820`?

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

* `entries0456` to `entries0463` (one example, the November profile): the stored
  numbers.
* `entries0456_eq` to `entries0463_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `456` of the mesh, as the kernel computes them. -/
noncomputable def entries0456 : ℕ := kernel_nat% (rowPack 456)

/-- The stored number is `rowPack 456`. -/
theorem entries0456_eq : rowPack 456 = entries0456 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `457` of the mesh, as the kernel computes them. -/
noncomputable def entries0457 : ℕ := kernel_nat% (rowPack 457)

/-- The stored number is `rowPack 457`. -/
theorem entries0457_eq : rowPack 457 = entries0457 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `458` of the mesh, as the kernel computes them. -/
noncomputable def entries0458 : ℕ := kernel_nat% (rowPack 458)

/-- The stored number is `rowPack 458`. -/
theorem entries0458_eq : rowPack 458 = entries0458 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `459` of the mesh, as the kernel computes them. -/
noncomputable def entries0459 : ℕ := kernel_nat% (rowPack 459)

/-- The stored number is `rowPack 459`. -/
theorem entries0459_eq : rowPack 459 = entries0459 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `460` of the mesh, as the kernel computes them. -/
noncomputable def entries0460 : ℕ := kernel_nat% (rowPack 460)

/-- The stored number is `rowPack 460`. -/
theorem entries0460_eq : rowPack 460 = entries0460 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `461` of the mesh, as the kernel computes them. -/
noncomputable def entries0461 : ℕ := kernel_nat% (rowPack 461)

/-- The stored number is `rowPack 461`. -/
theorem entries0461_eq : rowPack 461 = entries0461 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `462` of the mesh, as the kernel computes them. -/
noncomputable def entries0462 : ℕ := kernel_nat% (rowPack 462)

/-- The stored number is `rowPack 462`. -/
theorem entries0462_eq : rowPack 462 = entries0462 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `463` of the mesh, as the kernel computes them. -/
noncomputable def entries0463 : ℕ := kernel_nat% (rowPack 463)

/-- The stored number is `rowPack 463`. -/
theorem entries0463_eq : rowPack 463 = entries0463 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
