/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests017

/-!
# The rows 208 to 215 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `208` to `215` of the mesh `β_j = j π / 2820`?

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

* `entries0208` to `entries0215` (one example, the November profile): the stored
  numbers.
* `entries0208_eq` to `entries0215_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `208` of the mesh, as the kernel computes them. -/
noncomputable def entries0208 : ℕ := kernel_nat% (rowPack 208)

/-- The stored number is `rowPack 208`. -/
theorem entries0208_eq : rowPack 208 = entries0208 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `209` of the mesh, as the kernel computes them. -/
noncomputable def entries0209 : ℕ := kernel_nat% (rowPack 209)

/-- The stored number is `rowPack 209`. -/
theorem entries0209_eq : rowPack 209 = entries0209 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `210` of the mesh, as the kernel computes them. -/
noncomputable def entries0210 : ℕ := kernel_nat% (rowPack 210)

/-- The stored number is `rowPack 210`. -/
theorem entries0210_eq : rowPack 210 = entries0210 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `211` of the mesh, as the kernel computes them. -/
noncomputable def entries0211 : ℕ := kernel_nat% (rowPack 211)

/-- The stored number is `rowPack 211`. -/
theorem entries0211_eq : rowPack 211 = entries0211 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `212` of the mesh, as the kernel computes them. -/
noncomputable def entries0212 : ℕ := kernel_nat% (rowPack 212)

/-- The stored number is `rowPack 212`. -/
theorem entries0212_eq : rowPack 212 = entries0212 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `213` of the mesh, as the kernel computes them. -/
noncomputable def entries0213 : ℕ := kernel_nat% (rowPack 213)

/-- The stored number is `rowPack 213`. -/
theorem entries0213_eq : rowPack 213 = entries0213 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `214` of the mesh, as the kernel computes them. -/
noncomputable def entries0214 : ℕ := kernel_nat% (rowPack 214)

/-- The stored number is `rowPack 214`. -/
theorem entries0214_eq : rowPack 214 = entries0214 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `215` of the mesh, as the kernel computes them. -/
noncomputable def entries0215 : ℕ := kernel_nat% (rowPack 215)

/-- The stored number is `rowPack 215`. -/
theorem entries0215_eq : rowPack 215 = entries0215 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
