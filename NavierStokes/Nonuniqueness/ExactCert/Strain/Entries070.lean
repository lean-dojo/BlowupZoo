/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests061

/-!
# The rows 560 to 567 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `560` to `567` of the mesh `β_j = j π / 2820`?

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

* `entries0560` to `entries0567` (one example, the November profile): the stored
  numbers.
* `entries0560_eq` to `entries0567_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `560` of the mesh, as the kernel computes them. -/
noncomputable def entries0560 : ℕ := kernel_nat% (rowPack 560)

/-- The stored number is `rowPack 560`. -/
theorem entries0560_eq : rowPack 560 = entries0560 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `561` of the mesh, as the kernel computes them. -/
noncomputable def entries0561 : ℕ := kernel_nat% (rowPack 561)

/-- The stored number is `rowPack 561`. -/
theorem entries0561_eq : rowPack 561 = entries0561 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `562` of the mesh, as the kernel computes them. -/
noncomputable def entries0562 : ℕ := kernel_nat% (rowPack 562)

/-- The stored number is `rowPack 562`. -/
theorem entries0562_eq : rowPack 562 = entries0562 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `563` of the mesh, as the kernel computes them. -/
noncomputable def entries0563 : ℕ := kernel_nat% (rowPack 563)

/-- The stored number is `rowPack 563`. -/
theorem entries0563_eq : rowPack 563 = entries0563 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `564` of the mesh, as the kernel computes them. -/
noncomputable def entries0564 : ℕ := kernel_nat% (rowPack 564)

/-- The stored number is `rowPack 564`. -/
theorem entries0564_eq : rowPack 564 = entries0564 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `565` of the mesh, as the kernel computes them. -/
noncomputable def entries0565 : ℕ := kernel_nat% (rowPack 565)

/-- The stored number is `rowPack 565`. -/
theorem entries0565_eq : rowPack 565 = entries0565 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `566` of the mesh, as the kernel computes them. -/
noncomputable def entries0566 : ℕ := kernel_nat% (rowPack 566)

/-- The stored number is `rowPack 566`. -/
theorem entries0566_eq : rowPack 566 = entries0566 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `567` of the mesh, as the kernel computes them. -/
noncomputable def entries0567 : ℕ := kernel_nat% (rowPack 567)

/-- The stored number is `rowPack 567`. -/
theorem entries0567_eq : rowPack 567 = entries0567 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
