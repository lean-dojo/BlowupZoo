/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests021

/-!
# The rows 240 to 247 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `240` to `247` of the mesh `β_j = j π / 2820`?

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

* `entries0240` to `entries0247` (one example, the November profile): the stored
  numbers.
* `entries0240_eq` to `entries0247_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `240` of the mesh, as the kernel computes them. -/
noncomputable def entries0240 : ℕ := kernel_nat% (rowPack 240)

/-- The stored number is `rowPack 240`. -/
theorem entries0240_eq : rowPack 240 = entries0240 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `241` of the mesh, as the kernel computes them. -/
noncomputable def entries0241 : ℕ := kernel_nat% (rowPack 241)

/-- The stored number is `rowPack 241`. -/
theorem entries0241_eq : rowPack 241 = entries0241 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `242` of the mesh, as the kernel computes them. -/
noncomputable def entries0242 : ℕ := kernel_nat% (rowPack 242)

/-- The stored number is `rowPack 242`. -/
theorem entries0242_eq : rowPack 242 = entries0242 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `243` of the mesh, as the kernel computes them. -/
noncomputable def entries0243 : ℕ := kernel_nat% (rowPack 243)

/-- The stored number is `rowPack 243`. -/
theorem entries0243_eq : rowPack 243 = entries0243 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `244` of the mesh, as the kernel computes them. -/
noncomputable def entries0244 : ℕ := kernel_nat% (rowPack 244)

/-- The stored number is `rowPack 244`. -/
theorem entries0244_eq : rowPack 244 = entries0244 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `245` of the mesh, as the kernel computes them. -/
noncomputable def entries0245 : ℕ := kernel_nat% (rowPack 245)

/-- The stored number is `rowPack 245`. -/
theorem entries0245_eq : rowPack 245 = entries0245 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `246` of the mesh, as the kernel computes them. -/
noncomputable def entries0246 : ℕ := kernel_nat% (rowPack 246)

/-- The stored number is `rowPack 246`. -/
theorem entries0246_eq : rowPack 246 = entries0246 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `247` of the mesh, as the kernel computes them. -/
noncomputable def entries0247 : ℕ := kernel_nat% (rowPack 247)

/-- The stored number is `rowPack 247`. -/
theorem entries0247_eq : rowPack 247 = entries0247 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
