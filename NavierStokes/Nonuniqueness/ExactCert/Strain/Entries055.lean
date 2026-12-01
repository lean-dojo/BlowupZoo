/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests046

/-!
# The rows 440 to 447 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `440` to `447` of the mesh `β_j = j π / 2820`?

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

* `entries0440` to `entries0447` (one example, the November profile): the stored
  numbers.
* `entries0440_eq` to `entries0447_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `440` of the mesh, as the kernel computes them. -/
noncomputable def entries0440 : ℕ := kernel_nat% (rowPack 440)

/-- The stored number is `rowPack 440`. -/
theorem entries0440_eq : rowPack 440 = entries0440 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `441` of the mesh, as the kernel computes them. -/
noncomputable def entries0441 : ℕ := kernel_nat% (rowPack 441)

/-- The stored number is `rowPack 441`. -/
theorem entries0441_eq : rowPack 441 = entries0441 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `442` of the mesh, as the kernel computes them. -/
noncomputable def entries0442 : ℕ := kernel_nat% (rowPack 442)

/-- The stored number is `rowPack 442`. -/
theorem entries0442_eq : rowPack 442 = entries0442 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `443` of the mesh, as the kernel computes them. -/
noncomputable def entries0443 : ℕ := kernel_nat% (rowPack 443)

/-- The stored number is `rowPack 443`. -/
theorem entries0443_eq : rowPack 443 = entries0443 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `444` of the mesh, as the kernel computes them. -/
noncomputable def entries0444 : ℕ := kernel_nat% (rowPack 444)

/-- The stored number is `rowPack 444`. -/
theorem entries0444_eq : rowPack 444 = entries0444 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `445` of the mesh, as the kernel computes them. -/
noncomputable def entries0445 : ℕ := kernel_nat% (rowPack 445)

/-- The stored number is `rowPack 445`. -/
theorem entries0445_eq : rowPack 445 = entries0445 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `446` of the mesh, as the kernel computes them. -/
noncomputable def entries0446 : ℕ := kernel_nat% (rowPack 446)

/-- The stored number is `rowPack 446`. -/
theorem entries0446_eq : rowPack 446 = entries0446 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `447` of the mesh, as the kernel computes them. -/
noncomputable def entries0447 : ℕ := kernel_nat% (rowPack 447)

/-- The stored number is `rowPack 447`. -/
theorem entries0447_eq : rowPack 447 = entries0447 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
