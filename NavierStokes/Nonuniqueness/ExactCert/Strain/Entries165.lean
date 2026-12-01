/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests156

/-!
# The rows 1320 to 1327 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1320` to `1327` of the mesh `β_j = j π / 2820`?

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

* `entries1320` to `entries1327` (one example, the November profile): the stored
  numbers.
* `entries1320_eq` to `entries1327_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1320` of the mesh, as the kernel computes them. -/
noncomputable def entries1320 : ℕ := kernel_nat% (rowPack 1320)

/-- The stored number is `rowPack 1320`. -/
theorem entries1320_eq : rowPack 1320 = entries1320 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1321` of the mesh, as the kernel computes them. -/
noncomputable def entries1321 : ℕ := kernel_nat% (rowPack 1321)

/-- The stored number is `rowPack 1321`. -/
theorem entries1321_eq : rowPack 1321 = entries1321 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1322` of the mesh, as the kernel computes them. -/
noncomputable def entries1322 : ℕ := kernel_nat% (rowPack 1322)

/-- The stored number is `rowPack 1322`. -/
theorem entries1322_eq : rowPack 1322 = entries1322 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1323` of the mesh, as the kernel computes them. -/
noncomputable def entries1323 : ℕ := kernel_nat% (rowPack 1323)

/-- The stored number is `rowPack 1323`. -/
theorem entries1323_eq : rowPack 1323 = entries1323 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1324` of the mesh, as the kernel computes them. -/
noncomputable def entries1324 : ℕ := kernel_nat% (rowPack 1324)

/-- The stored number is `rowPack 1324`. -/
theorem entries1324_eq : rowPack 1324 = entries1324 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1325` of the mesh, as the kernel computes them. -/
noncomputable def entries1325 : ℕ := kernel_nat% (rowPack 1325)

/-- The stored number is `rowPack 1325`. -/
theorem entries1325_eq : rowPack 1325 = entries1325 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1326` of the mesh, as the kernel computes them. -/
noncomputable def entries1326 : ℕ := kernel_nat% (rowPack 1326)

/-- The stored number is `rowPack 1326`. -/
theorem entries1326_eq : rowPack 1326 = entries1326 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1327` of the mesh, as the kernel computes them. -/
noncomputable def entries1327 : ℕ := kernel_nat% (rowPack 1327)

/-- The stored number is `rowPack 1327`. -/
theorem entries1327_eq : rowPack 1327 = entries1327 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
