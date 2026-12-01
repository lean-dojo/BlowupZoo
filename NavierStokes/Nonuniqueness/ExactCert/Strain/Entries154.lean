/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests145

/-!
# The rows 1232 to 1239 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1232` to `1239` of the mesh `β_j = j π / 2820`?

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

* `entries1232` to `entries1239` (one example, the November profile): the stored
  numbers.
* `entries1232_eq` to `entries1239_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1232` of the mesh, as the kernel computes them. -/
noncomputable def entries1232 : ℕ := kernel_nat% (rowPack 1232)

/-- The stored number is `rowPack 1232`. -/
theorem entries1232_eq : rowPack 1232 = entries1232 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1233` of the mesh, as the kernel computes them. -/
noncomputable def entries1233 : ℕ := kernel_nat% (rowPack 1233)

/-- The stored number is `rowPack 1233`. -/
theorem entries1233_eq : rowPack 1233 = entries1233 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1234` of the mesh, as the kernel computes them. -/
noncomputable def entries1234 : ℕ := kernel_nat% (rowPack 1234)

/-- The stored number is `rowPack 1234`. -/
theorem entries1234_eq : rowPack 1234 = entries1234 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1235` of the mesh, as the kernel computes them. -/
noncomputable def entries1235 : ℕ := kernel_nat% (rowPack 1235)

/-- The stored number is `rowPack 1235`. -/
theorem entries1235_eq : rowPack 1235 = entries1235 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1236` of the mesh, as the kernel computes them. -/
noncomputable def entries1236 : ℕ := kernel_nat% (rowPack 1236)

/-- The stored number is `rowPack 1236`. -/
theorem entries1236_eq : rowPack 1236 = entries1236 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1237` of the mesh, as the kernel computes them. -/
noncomputable def entries1237 : ℕ := kernel_nat% (rowPack 1237)

/-- The stored number is `rowPack 1237`. -/
theorem entries1237_eq : rowPack 1237 = entries1237 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1238` of the mesh, as the kernel computes them. -/
noncomputable def entries1238 : ℕ := kernel_nat% (rowPack 1238)

/-- The stored number is `rowPack 1238`. -/
theorem entries1238_eq : rowPack 1238 = entries1238 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1239` of the mesh, as the kernel computes them. -/
noncomputable def entries1239 : ℕ := kernel_nat% (rowPack 1239)

/-- The stored number is `rowPack 1239`. -/
theorem entries1239_eq : rowPack 1239 = entries1239 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
