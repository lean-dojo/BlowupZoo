/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests030

/-!
# The rows 312 to 319 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `312` to `319` of the mesh `β_j = j π / 2820`?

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

* `entries0312` to `entries0319` (one example, the November profile): the stored
  numbers.
* `entries0312_eq` to `entries0319_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `312` of the mesh, as the kernel computes them. -/
noncomputable def entries0312 : ℕ := kernel_nat% (rowPack 312)

/-- The stored number is `rowPack 312`. -/
theorem entries0312_eq : rowPack 312 = entries0312 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `313` of the mesh, as the kernel computes them. -/
noncomputable def entries0313 : ℕ := kernel_nat% (rowPack 313)

/-- The stored number is `rowPack 313`. -/
theorem entries0313_eq : rowPack 313 = entries0313 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `314` of the mesh, as the kernel computes them. -/
noncomputable def entries0314 : ℕ := kernel_nat% (rowPack 314)

/-- The stored number is `rowPack 314`. -/
theorem entries0314_eq : rowPack 314 = entries0314 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `315` of the mesh, as the kernel computes them. -/
noncomputable def entries0315 : ℕ := kernel_nat% (rowPack 315)

/-- The stored number is `rowPack 315`. -/
theorem entries0315_eq : rowPack 315 = entries0315 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `316` of the mesh, as the kernel computes them. -/
noncomputable def entries0316 : ℕ := kernel_nat% (rowPack 316)

/-- The stored number is `rowPack 316`. -/
theorem entries0316_eq : rowPack 316 = entries0316 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `317` of the mesh, as the kernel computes them. -/
noncomputable def entries0317 : ℕ := kernel_nat% (rowPack 317)

/-- The stored number is `rowPack 317`. -/
theorem entries0317_eq : rowPack 317 = entries0317 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `318` of the mesh, as the kernel computes them. -/
noncomputable def entries0318 : ℕ := kernel_nat% (rowPack 318)

/-- The stored number is `rowPack 318`. -/
theorem entries0318_eq : rowPack 318 = entries0318 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `319` of the mesh, as the kernel computes them. -/
noncomputable def entries0319 : ℕ := kernel_nat% (rowPack 319)

/-- The stored number is `rowPack 319`. -/
theorem entries0319_eq : rowPack 319 = entries0319 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
