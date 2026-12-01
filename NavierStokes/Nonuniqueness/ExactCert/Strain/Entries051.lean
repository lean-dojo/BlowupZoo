/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests042

/-!
# The rows 408 to 415 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `408` to `415` of the mesh `β_j = j π / 2820`?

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

* `entries0408` to `entries0415` (one example, the November profile): the stored
  numbers.
* `entries0408_eq` to `entries0415_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `408` of the mesh, as the kernel computes them. -/
noncomputable def entries0408 : ℕ := kernel_nat% (rowPack 408)

/-- The stored number is `rowPack 408`. -/
theorem entries0408_eq : rowPack 408 = entries0408 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `409` of the mesh, as the kernel computes them. -/
noncomputable def entries0409 : ℕ := kernel_nat% (rowPack 409)

/-- The stored number is `rowPack 409`. -/
theorem entries0409_eq : rowPack 409 = entries0409 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `410` of the mesh, as the kernel computes them. -/
noncomputable def entries0410 : ℕ := kernel_nat% (rowPack 410)

/-- The stored number is `rowPack 410`. -/
theorem entries0410_eq : rowPack 410 = entries0410 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `411` of the mesh, as the kernel computes them. -/
noncomputable def entries0411 : ℕ := kernel_nat% (rowPack 411)

/-- The stored number is `rowPack 411`. -/
theorem entries0411_eq : rowPack 411 = entries0411 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `412` of the mesh, as the kernel computes them. -/
noncomputable def entries0412 : ℕ := kernel_nat% (rowPack 412)

/-- The stored number is `rowPack 412`. -/
theorem entries0412_eq : rowPack 412 = entries0412 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `413` of the mesh, as the kernel computes them. -/
noncomputable def entries0413 : ℕ := kernel_nat% (rowPack 413)

/-- The stored number is `rowPack 413`. -/
theorem entries0413_eq : rowPack 413 = entries0413 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `414` of the mesh, as the kernel computes them. -/
noncomputable def entries0414 : ℕ := kernel_nat% (rowPack 414)

/-- The stored number is `rowPack 414`. -/
theorem entries0414_eq : rowPack 414 = entries0414 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `415` of the mesh, as the kernel computes them. -/
noncomputable def entries0415 : ℕ := kernel_nat% (rowPack 415)

/-- The stored number is `rowPack 415`. -/
theorem entries0415_eq : rowPack 415 = entries0415 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
