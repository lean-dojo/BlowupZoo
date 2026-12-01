/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests019

/-!
# The rows 224 to 231 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `224` to `231` of the mesh `β_j = j π / 2820`?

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

* `entries0224` to `entries0231` (one example, the November profile): the stored
  numbers.
* `entries0224_eq` to `entries0231_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `224` of the mesh, as the kernel computes them. -/
noncomputable def entries0224 : ℕ := kernel_nat% (rowPack 224)

/-- The stored number is `rowPack 224`. -/
theorem entries0224_eq : rowPack 224 = entries0224 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `225` of the mesh, as the kernel computes them. -/
noncomputable def entries0225 : ℕ := kernel_nat% (rowPack 225)

/-- The stored number is `rowPack 225`. -/
theorem entries0225_eq : rowPack 225 = entries0225 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `226` of the mesh, as the kernel computes them. -/
noncomputable def entries0226 : ℕ := kernel_nat% (rowPack 226)

/-- The stored number is `rowPack 226`. -/
theorem entries0226_eq : rowPack 226 = entries0226 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `227` of the mesh, as the kernel computes them. -/
noncomputable def entries0227 : ℕ := kernel_nat% (rowPack 227)

/-- The stored number is `rowPack 227`. -/
theorem entries0227_eq : rowPack 227 = entries0227 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `228` of the mesh, as the kernel computes them. -/
noncomputable def entries0228 : ℕ := kernel_nat% (rowPack 228)

/-- The stored number is `rowPack 228`. -/
theorem entries0228_eq : rowPack 228 = entries0228 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `229` of the mesh, as the kernel computes them. -/
noncomputable def entries0229 : ℕ := kernel_nat% (rowPack 229)

/-- The stored number is `rowPack 229`. -/
theorem entries0229_eq : rowPack 229 = entries0229 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `230` of the mesh, as the kernel computes them. -/
noncomputable def entries0230 : ℕ := kernel_nat% (rowPack 230)

/-- The stored number is `rowPack 230`. -/
theorem entries0230_eq : rowPack 230 = entries0230 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `231` of the mesh, as the kernel computes them. -/
noncomputable def entries0231 : ℕ := kernel_nat% (rowPack 231)

/-- The stored number is `rowPack 231`. -/
theorem entries0231_eq : rowPack 231 = entries0231 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
