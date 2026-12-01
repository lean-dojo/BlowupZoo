/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests023

/-!
# The rows 256 to 263 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `256` to `263` of the mesh `β_j = j π / 2820`?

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

* `entries0256` to `entries0263` (one example, the November profile): the stored
  numbers.
* `entries0256_eq` to `entries0263_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `256` of the mesh, as the kernel computes them. -/
noncomputable def entries0256 : ℕ := kernel_nat% (rowPack 256)

/-- The stored number is `rowPack 256`. -/
theorem entries0256_eq : rowPack 256 = entries0256 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `257` of the mesh, as the kernel computes them. -/
noncomputable def entries0257 : ℕ := kernel_nat% (rowPack 257)

/-- The stored number is `rowPack 257`. -/
theorem entries0257_eq : rowPack 257 = entries0257 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `258` of the mesh, as the kernel computes them. -/
noncomputable def entries0258 : ℕ := kernel_nat% (rowPack 258)

/-- The stored number is `rowPack 258`. -/
theorem entries0258_eq : rowPack 258 = entries0258 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `259` of the mesh, as the kernel computes them. -/
noncomputable def entries0259 : ℕ := kernel_nat% (rowPack 259)

/-- The stored number is `rowPack 259`. -/
theorem entries0259_eq : rowPack 259 = entries0259 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `260` of the mesh, as the kernel computes them. -/
noncomputable def entries0260 : ℕ := kernel_nat% (rowPack 260)

/-- The stored number is `rowPack 260`. -/
theorem entries0260_eq : rowPack 260 = entries0260 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `261` of the mesh, as the kernel computes them. -/
noncomputable def entries0261 : ℕ := kernel_nat% (rowPack 261)

/-- The stored number is `rowPack 261`. -/
theorem entries0261_eq : rowPack 261 = entries0261 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `262` of the mesh, as the kernel computes them. -/
noncomputable def entries0262 : ℕ := kernel_nat% (rowPack 262)

/-- The stored number is `rowPack 262`. -/
theorem entries0262_eq : rowPack 262 = entries0262 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `263` of the mesh, as the kernel computes them. -/
noncomputable def entries0263 : ℕ := kernel_nat% (rowPack 263)

/-- The stored number is `rowPack 263`. -/
theorem entries0263_eq : rowPack 263 = entries0263 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
