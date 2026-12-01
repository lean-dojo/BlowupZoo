/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests167

/-!
# The rows 1408 to 1410 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1408` to `1410` of the mesh `β_j = j π / 2820`?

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

* `entries1408` to `entries1410` (one example, the November profile): the stored
  numbers.
* `entries1408_eq` to `entries1410_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1408` of the mesh, as the kernel computes them. -/
noncomputable def entries1408 : ℕ := kernel_nat% (rowPack 1408)

/-- The stored number is `rowPack 1408`. -/
theorem entries1408_eq : rowPack 1408 = entries1408 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1409` of the mesh, as the kernel computes them. -/
noncomputable def entries1409 : ℕ := kernel_nat% (rowPack 1409)

/-- The stored number is `rowPack 1409`. -/
theorem entries1409_eq : rowPack 1409 = entries1409 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1410` of the mesh, as the kernel computes them. -/
noncomputable def entries1410 : ℕ := kernel_nat% (rowPack 1410)

/-- The stored number is `rowPack 1410`. -/
theorem entries1410_eq : rowPack 1410 = entries1410 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
