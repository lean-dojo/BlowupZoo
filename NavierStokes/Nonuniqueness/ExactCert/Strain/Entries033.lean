/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests024

/-!
# The rows 264 to 271 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `264` to `271` of the mesh `β_j = j π / 2820`?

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

* `entries0264` to `entries0271` (one example, the November profile): the stored
  numbers.
* `entries0264_eq` to `entries0271_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `264` of the mesh, as the kernel computes them. -/
noncomputable def entries0264 : ℕ := kernel_nat% (rowPack 264)

/-- The stored number is `rowPack 264`. -/
theorem entries0264_eq : rowPack 264 = entries0264 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `265` of the mesh, as the kernel computes them. -/
noncomputable def entries0265 : ℕ := kernel_nat% (rowPack 265)

/-- The stored number is `rowPack 265`. -/
theorem entries0265_eq : rowPack 265 = entries0265 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `266` of the mesh, as the kernel computes them. -/
noncomputable def entries0266 : ℕ := kernel_nat% (rowPack 266)

/-- The stored number is `rowPack 266`. -/
theorem entries0266_eq : rowPack 266 = entries0266 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `267` of the mesh, as the kernel computes them. -/
noncomputable def entries0267 : ℕ := kernel_nat% (rowPack 267)

/-- The stored number is `rowPack 267`. -/
theorem entries0267_eq : rowPack 267 = entries0267 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `268` of the mesh, as the kernel computes them. -/
noncomputable def entries0268 : ℕ := kernel_nat% (rowPack 268)

/-- The stored number is `rowPack 268`. -/
theorem entries0268_eq : rowPack 268 = entries0268 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `269` of the mesh, as the kernel computes them. -/
noncomputable def entries0269 : ℕ := kernel_nat% (rowPack 269)

/-- The stored number is `rowPack 269`. -/
theorem entries0269_eq : rowPack 269 = entries0269 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `270` of the mesh, as the kernel computes them. -/
noncomputable def entries0270 : ℕ := kernel_nat% (rowPack 270)

/-- The stored number is `rowPack 270`. -/
theorem entries0270_eq : rowPack 270 = entries0270 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `271` of the mesh, as the kernel computes them. -/
noncomputable def entries0271 : ℕ := kernel_nat% (rowPack 271)

/-- The stored number is `rowPack 271`. -/
theorem entries0271_eq : rowPack 271 = entries0271 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
