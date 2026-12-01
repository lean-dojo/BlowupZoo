/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests067

/-!
# The rows 608 to 615 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `608` to `615` of the mesh `β_j = j π / 2820`?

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

* `entries0608` to `entries0615` (one example, the November profile): the stored
  numbers.
* `entries0608_eq` to `entries0615_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `608` of the mesh, as the kernel computes them. -/
noncomputable def entries0608 : ℕ := kernel_nat% (rowPack 608)

/-- The stored number is `rowPack 608`. -/
theorem entries0608_eq : rowPack 608 = entries0608 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `609` of the mesh, as the kernel computes them. -/
noncomputable def entries0609 : ℕ := kernel_nat% (rowPack 609)

/-- The stored number is `rowPack 609`. -/
theorem entries0609_eq : rowPack 609 = entries0609 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `610` of the mesh, as the kernel computes them. -/
noncomputable def entries0610 : ℕ := kernel_nat% (rowPack 610)

/-- The stored number is `rowPack 610`. -/
theorem entries0610_eq : rowPack 610 = entries0610 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `611` of the mesh, as the kernel computes them. -/
noncomputable def entries0611 : ℕ := kernel_nat% (rowPack 611)

/-- The stored number is `rowPack 611`. -/
theorem entries0611_eq : rowPack 611 = entries0611 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `612` of the mesh, as the kernel computes them. -/
noncomputable def entries0612 : ℕ := kernel_nat% (rowPack 612)

/-- The stored number is `rowPack 612`. -/
theorem entries0612_eq : rowPack 612 = entries0612 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `613` of the mesh, as the kernel computes them. -/
noncomputable def entries0613 : ℕ := kernel_nat% (rowPack 613)

/-- The stored number is `rowPack 613`. -/
theorem entries0613_eq : rowPack 613 = entries0613 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `614` of the mesh, as the kernel computes them. -/
noncomputable def entries0614 : ℕ := kernel_nat% (rowPack 614)

/-- The stored number is `rowPack 614`. -/
theorem entries0614_eq : rowPack 614 = entries0614 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `615` of the mesh, as the kernel computes them. -/
noncomputable def entries0615 : ℕ := kernel_nat% (rowPack 615)

/-- The stored number is `rowPack 615`. -/
theorem entries0615_eq : rowPack 615 = entries0615 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
