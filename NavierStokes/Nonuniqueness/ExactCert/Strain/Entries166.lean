/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests157

/-!
# The rows 1328 to 1335 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1328` to `1335` of the mesh `β_j = j π / 2820`?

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

* `entries1328` to `entries1335` (one example, the November profile): the stored
  numbers.
* `entries1328_eq` to `entries1335_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1328` of the mesh, as the kernel computes them. -/
noncomputable def entries1328 : ℕ := kernel_nat% (rowPack 1328)

/-- The stored number is `rowPack 1328`. -/
theorem entries1328_eq : rowPack 1328 = entries1328 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1329` of the mesh, as the kernel computes them. -/
noncomputable def entries1329 : ℕ := kernel_nat% (rowPack 1329)

/-- The stored number is `rowPack 1329`. -/
theorem entries1329_eq : rowPack 1329 = entries1329 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1330` of the mesh, as the kernel computes them. -/
noncomputable def entries1330 : ℕ := kernel_nat% (rowPack 1330)

/-- The stored number is `rowPack 1330`. -/
theorem entries1330_eq : rowPack 1330 = entries1330 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1331` of the mesh, as the kernel computes them. -/
noncomputable def entries1331 : ℕ := kernel_nat% (rowPack 1331)

/-- The stored number is `rowPack 1331`. -/
theorem entries1331_eq : rowPack 1331 = entries1331 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1332` of the mesh, as the kernel computes them. -/
noncomputable def entries1332 : ℕ := kernel_nat% (rowPack 1332)

/-- The stored number is `rowPack 1332`. -/
theorem entries1332_eq : rowPack 1332 = entries1332 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1333` of the mesh, as the kernel computes them. -/
noncomputable def entries1333 : ℕ := kernel_nat% (rowPack 1333)

/-- The stored number is `rowPack 1333`. -/
theorem entries1333_eq : rowPack 1333 = entries1333 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1334` of the mesh, as the kernel computes them. -/
noncomputable def entries1334 : ℕ := kernel_nat% (rowPack 1334)

/-- The stored number is `rowPack 1334`. -/
theorem entries1334_eq : rowPack 1334 = entries1334 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1335` of the mesh, as the kernel computes them. -/
noncomputable def entries1335 : ℕ := kernel_nat% (rowPack 1335)

/-- The stored number is `rowPack 1335`. -/
theorem entries1335_eq : rowPack 1335 = entries1335 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
