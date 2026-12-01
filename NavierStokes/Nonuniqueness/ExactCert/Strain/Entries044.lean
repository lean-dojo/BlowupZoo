/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests035

/-!
# The rows 352 to 359 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `352` to `359` of the mesh `β_j = j π / 2820`?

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

* `entries0352` to `entries0359` (one example, the November profile): the stored
  numbers.
* `entries0352_eq` to `entries0359_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `352` of the mesh, as the kernel computes them. -/
noncomputable def entries0352 : ℕ := kernel_nat% (rowPack 352)

/-- The stored number is `rowPack 352`. -/
theorem entries0352_eq : rowPack 352 = entries0352 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `353` of the mesh, as the kernel computes them. -/
noncomputable def entries0353 : ℕ := kernel_nat% (rowPack 353)

/-- The stored number is `rowPack 353`. -/
theorem entries0353_eq : rowPack 353 = entries0353 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `354` of the mesh, as the kernel computes them. -/
noncomputable def entries0354 : ℕ := kernel_nat% (rowPack 354)

/-- The stored number is `rowPack 354`. -/
theorem entries0354_eq : rowPack 354 = entries0354 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `355` of the mesh, as the kernel computes them. -/
noncomputable def entries0355 : ℕ := kernel_nat% (rowPack 355)

/-- The stored number is `rowPack 355`. -/
theorem entries0355_eq : rowPack 355 = entries0355 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `356` of the mesh, as the kernel computes them. -/
noncomputable def entries0356 : ℕ := kernel_nat% (rowPack 356)

/-- The stored number is `rowPack 356`. -/
theorem entries0356_eq : rowPack 356 = entries0356 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `357` of the mesh, as the kernel computes them. -/
noncomputable def entries0357 : ℕ := kernel_nat% (rowPack 357)

/-- The stored number is `rowPack 357`. -/
theorem entries0357_eq : rowPack 357 = entries0357 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `358` of the mesh, as the kernel computes them. -/
noncomputable def entries0358 : ℕ := kernel_nat% (rowPack 358)

/-- The stored number is `rowPack 358`. -/
theorem entries0358_eq : rowPack 358 = entries0358 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `359` of the mesh, as the kernel computes them. -/
noncomputable def entries0359 : ℕ := kernel_nat% (rowPack 359)

/-- The stored number is `rowPack 359`. -/
theorem entries0359_eq : rowPack 359 = entries0359 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
