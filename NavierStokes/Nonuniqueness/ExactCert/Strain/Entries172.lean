/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests163

/-!
# The rows 1376 to 1383 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1376` to `1383` of the mesh `β_j = j π / 2820`?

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

* `entries1376` to `entries1383` (one example, the November profile): the stored
  numbers.
* `entries1376_eq` to `entries1383_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1376` of the mesh, as the kernel computes them. -/
noncomputable def entries1376 : ℕ := kernel_nat% (rowPack 1376)

/-- The stored number is `rowPack 1376`. -/
theorem entries1376_eq : rowPack 1376 = entries1376 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1377` of the mesh, as the kernel computes them. -/
noncomputable def entries1377 : ℕ := kernel_nat% (rowPack 1377)

/-- The stored number is `rowPack 1377`. -/
theorem entries1377_eq : rowPack 1377 = entries1377 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1378` of the mesh, as the kernel computes them. -/
noncomputable def entries1378 : ℕ := kernel_nat% (rowPack 1378)

/-- The stored number is `rowPack 1378`. -/
theorem entries1378_eq : rowPack 1378 = entries1378 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1379` of the mesh, as the kernel computes them. -/
noncomputable def entries1379 : ℕ := kernel_nat% (rowPack 1379)

/-- The stored number is `rowPack 1379`. -/
theorem entries1379_eq : rowPack 1379 = entries1379 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1380` of the mesh, as the kernel computes them. -/
noncomputable def entries1380 : ℕ := kernel_nat% (rowPack 1380)

/-- The stored number is `rowPack 1380`. -/
theorem entries1380_eq : rowPack 1380 = entries1380 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1381` of the mesh, as the kernel computes them. -/
noncomputable def entries1381 : ℕ := kernel_nat% (rowPack 1381)

/-- The stored number is `rowPack 1381`. -/
theorem entries1381_eq : rowPack 1381 = entries1381 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1382` of the mesh, as the kernel computes them. -/
noncomputable def entries1382 : ℕ := kernel_nat% (rowPack 1382)

/-- The stored number is `rowPack 1382`. -/
theorem entries1382_eq : rowPack 1382 = entries1382 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1383` of the mesh, as the kernel computes them. -/
noncomputable def entries1383 : ℕ := kernel_nat% (rowPack 1383)

/-- The stored number is `rowPack 1383`. -/
theorem entries1383_eq : rowPack 1383 = entries1383 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
