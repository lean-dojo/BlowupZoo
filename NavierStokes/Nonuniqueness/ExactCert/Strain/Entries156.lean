/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests147

/-!
# The rows 1248 to 1255 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1248` to `1255` of the mesh `β_j = j π / 2820`?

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

* `entries1248` to `entries1255` (one example, the November profile): the stored
  numbers.
* `entries1248_eq` to `entries1255_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1248` of the mesh, as the kernel computes them. -/
noncomputable def entries1248 : ℕ := kernel_nat% (rowPack 1248)

/-- The stored number is `rowPack 1248`. -/
theorem entries1248_eq : rowPack 1248 = entries1248 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1249` of the mesh, as the kernel computes them. -/
noncomputable def entries1249 : ℕ := kernel_nat% (rowPack 1249)

/-- The stored number is `rowPack 1249`. -/
theorem entries1249_eq : rowPack 1249 = entries1249 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1250` of the mesh, as the kernel computes them. -/
noncomputable def entries1250 : ℕ := kernel_nat% (rowPack 1250)

/-- The stored number is `rowPack 1250`. -/
theorem entries1250_eq : rowPack 1250 = entries1250 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1251` of the mesh, as the kernel computes them. -/
noncomputable def entries1251 : ℕ := kernel_nat% (rowPack 1251)

/-- The stored number is `rowPack 1251`. -/
theorem entries1251_eq : rowPack 1251 = entries1251 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1252` of the mesh, as the kernel computes them. -/
noncomputable def entries1252 : ℕ := kernel_nat% (rowPack 1252)

/-- The stored number is `rowPack 1252`. -/
theorem entries1252_eq : rowPack 1252 = entries1252 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1253` of the mesh, as the kernel computes them. -/
noncomputable def entries1253 : ℕ := kernel_nat% (rowPack 1253)

/-- The stored number is `rowPack 1253`. -/
theorem entries1253_eq : rowPack 1253 = entries1253 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1254` of the mesh, as the kernel computes them. -/
noncomputable def entries1254 : ℕ := kernel_nat% (rowPack 1254)

/-- The stored number is `rowPack 1254`. -/
theorem entries1254_eq : rowPack 1254 = entries1254 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1255` of the mesh, as the kernel computes them. -/
noncomputable def entries1255 : ℕ := kernel_nat% (rowPack 1255)

/-- The stored number is `rowPack 1255`. -/
theorem entries1255_eq : rowPack 1255 = entries1255 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
