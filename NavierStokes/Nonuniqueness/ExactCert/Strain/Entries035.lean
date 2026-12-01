/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests026

/-!
# The rows 280 to 287 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `280` to `287` of the mesh `β_j = j π / 2820`?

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

* `entries0280` to `entries0287` (one example, the November profile): the stored
  numbers.
* `entries0280_eq` to `entries0287_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `280` of the mesh, as the kernel computes them. -/
noncomputable def entries0280 : ℕ := kernel_nat% (rowPack 280)

/-- The stored number is `rowPack 280`. -/
theorem entries0280_eq : rowPack 280 = entries0280 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `281` of the mesh, as the kernel computes them. -/
noncomputable def entries0281 : ℕ := kernel_nat% (rowPack 281)

/-- The stored number is `rowPack 281`. -/
theorem entries0281_eq : rowPack 281 = entries0281 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `282` of the mesh, as the kernel computes them. -/
noncomputable def entries0282 : ℕ := kernel_nat% (rowPack 282)

/-- The stored number is `rowPack 282`. -/
theorem entries0282_eq : rowPack 282 = entries0282 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `283` of the mesh, as the kernel computes them. -/
noncomputable def entries0283 : ℕ := kernel_nat% (rowPack 283)

/-- The stored number is `rowPack 283`. -/
theorem entries0283_eq : rowPack 283 = entries0283 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `284` of the mesh, as the kernel computes them. -/
noncomputable def entries0284 : ℕ := kernel_nat% (rowPack 284)

/-- The stored number is `rowPack 284`. -/
theorem entries0284_eq : rowPack 284 = entries0284 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `285` of the mesh, as the kernel computes them. -/
noncomputable def entries0285 : ℕ := kernel_nat% (rowPack 285)

/-- The stored number is `rowPack 285`. -/
theorem entries0285_eq : rowPack 285 = entries0285 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `286` of the mesh, as the kernel computes them. -/
noncomputable def entries0286 : ℕ := kernel_nat% (rowPack 286)

/-- The stored number is `rowPack 286`. -/
theorem entries0286_eq : rowPack 286 = entries0286 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `287` of the mesh, as the kernel computes them. -/
noncomputable def entries0287 : ℕ := kernel_nat% (rowPack 287)

/-- The stored number is `rowPack 287`. -/
theorem entries0287_eq : rowPack 287 = entries0287 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
