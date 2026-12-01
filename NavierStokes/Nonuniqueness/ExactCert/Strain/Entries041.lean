/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests032

/-!
# The rows 328 to 335 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `328` to `335` of the mesh `β_j = j π / 2820`?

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

* `entries0328` to `entries0335` (one example, the November profile): the stored
  numbers.
* `entries0328_eq` to `entries0335_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `328` of the mesh, as the kernel computes them. -/
noncomputable def entries0328 : ℕ := kernel_nat% (rowPack 328)

/-- The stored number is `rowPack 328`. -/
theorem entries0328_eq : rowPack 328 = entries0328 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `329` of the mesh, as the kernel computes them. -/
noncomputable def entries0329 : ℕ := kernel_nat% (rowPack 329)

/-- The stored number is `rowPack 329`. -/
theorem entries0329_eq : rowPack 329 = entries0329 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `330` of the mesh, as the kernel computes them. -/
noncomputable def entries0330 : ℕ := kernel_nat% (rowPack 330)

/-- The stored number is `rowPack 330`. -/
theorem entries0330_eq : rowPack 330 = entries0330 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `331` of the mesh, as the kernel computes them. -/
noncomputable def entries0331 : ℕ := kernel_nat% (rowPack 331)

/-- The stored number is `rowPack 331`. -/
theorem entries0331_eq : rowPack 331 = entries0331 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `332` of the mesh, as the kernel computes them. -/
noncomputable def entries0332 : ℕ := kernel_nat% (rowPack 332)

/-- The stored number is `rowPack 332`. -/
theorem entries0332_eq : rowPack 332 = entries0332 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `333` of the mesh, as the kernel computes them. -/
noncomputable def entries0333 : ℕ := kernel_nat% (rowPack 333)

/-- The stored number is `rowPack 333`. -/
theorem entries0333_eq : rowPack 333 = entries0333 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `334` of the mesh, as the kernel computes them. -/
noncomputable def entries0334 : ℕ := kernel_nat% (rowPack 334)

/-- The stored number is `rowPack 334`. -/
theorem entries0334_eq : rowPack 334 = entries0334 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `335` of the mesh, as the kernel computes them. -/
noncomputable def entries0335 : ℕ := kernel_nat% (rowPack 335)

/-- The stored number is `rowPack 335`. -/
theorem entries0335_eq : rowPack 335 = entries0335 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
