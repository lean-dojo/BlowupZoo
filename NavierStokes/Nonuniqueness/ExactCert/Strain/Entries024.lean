/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests015

/-!
# The rows 192 to 199 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `192` to `199` of the mesh `β_j = j π / 2820`?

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

* `entries0192` to `entries0199` (one example, the November profile): the stored
  numbers.
* `entries0192_eq` to `entries0199_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `192` of the mesh, as the kernel computes them. -/
noncomputable def entries0192 : ℕ := kernel_nat% (rowPack 192)

/-- The stored number is `rowPack 192`. -/
theorem entries0192_eq : rowPack 192 = entries0192 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `193` of the mesh, as the kernel computes them. -/
noncomputable def entries0193 : ℕ := kernel_nat% (rowPack 193)

/-- The stored number is `rowPack 193`. -/
theorem entries0193_eq : rowPack 193 = entries0193 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `194` of the mesh, as the kernel computes them. -/
noncomputable def entries0194 : ℕ := kernel_nat% (rowPack 194)

/-- The stored number is `rowPack 194`. -/
theorem entries0194_eq : rowPack 194 = entries0194 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `195` of the mesh, as the kernel computes them. -/
noncomputable def entries0195 : ℕ := kernel_nat% (rowPack 195)

/-- The stored number is `rowPack 195`. -/
theorem entries0195_eq : rowPack 195 = entries0195 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `196` of the mesh, as the kernel computes them. -/
noncomputable def entries0196 : ℕ := kernel_nat% (rowPack 196)

/-- The stored number is `rowPack 196`. -/
theorem entries0196_eq : rowPack 196 = entries0196 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `197` of the mesh, as the kernel computes them. -/
noncomputable def entries0197 : ℕ := kernel_nat% (rowPack 197)

/-- The stored number is `rowPack 197`. -/
theorem entries0197_eq : rowPack 197 = entries0197 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `198` of the mesh, as the kernel computes them. -/
noncomputable def entries0198 : ℕ := kernel_nat% (rowPack 198)

/-- The stored number is `rowPack 198`. -/
theorem entries0198_eq : rowPack 198 = entries0198 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `199` of the mesh, as the kernel computes them. -/
noncomputable def entries0199 : ℕ := kernel_nat% (rowPack 199)

/-- The stored number is `rowPack 199`. -/
theorem entries0199_eq : rowPack 199 = entries0199 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
