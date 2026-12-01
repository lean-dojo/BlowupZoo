/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests038

/-!
# The rows 376 to 383 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `376` to `383` of the mesh `β_j = j π / 2820`?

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

* `entries0376` to `entries0383` (one example, the November profile): the stored
  numbers.
* `entries0376_eq` to `entries0383_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `376` of the mesh, as the kernel computes them. -/
noncomputable def entries0376 : ℕ := kernel_nat% (rowPack 376)

/-- The stored number is `rowPack 376`. -/
theorem entries0376_eq : rowPack 376 = entries0376 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `377` of the mesh, as the kernel computes them. -/
noncomputable def entries0377 : ℕ := kernel_nat% (rowPack 377)

/-- The stored number is `rowPack 377`. -/
theorem entries0377_eq : rowPack 377 = entries0377 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `378` of the mesh, as the kernel computes them. -/
noncomputable def entries0378 : ℕ := kernel_nat% (rowPack 378)

/-- The stored number is `rowPack 378`. -/
theorem entries0378_eq : rowPack 378 = entries0378 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `379` of the mesh, as the kernel computes them. -/
noncomputable def entries0379 : ℕ := kernel_nat% (rowPack 379)

/-- The stored number is `rowPack 379`. -/
theorem entries0379_eq : rowPack 379 = entries0379 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `380` of the mesh, as the kernel computes them. -/
noncomputable def entries0380 : ℕ := kernel_nat% (rowPack 380)

/-- The stored number is `rowPack 380`. -/
theorem entries0380_eq : rowPack 380 = entries0380 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `381` of the mesh, as the kernel computes them. -/
noncomputable def entries0381 : ℕ := kernel_nat% (rowPack 381)

/-- The stored number is `rowPack 381`. -/
theorem entries0381_eq : rowPack 381 = entries0381 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `382` of the mesh, as the kernel computes them. -/
noncomputable def entries0382 : ℕ := kernel_nat% (rowPack 382)

/-- The stored number is `rowPack 382`. -/
theorem entries0382_eq : rowPack 382 = entries0382 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `383` of the mesh, as the kernel computes them. -/
noncomputable def entries0383 : ℕ := kernel_nat% (rowPack 383)

/-- The stored number is `rowPack 383`. -/
theorem entries0383_eq : rowPack 383 = entries0383 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
