/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests020

/-!
# The rows 232 to 239 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `232` to `239` of the mesh `β_j = j π / 2820`?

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

* `entries0232` to `entries0239` (one example, the November profile): the stored
  numbers.
* `entries0232_eq` to `entries0239_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `232` of the mesh, as the kernel computes them. -/
noncomputable def entries0232 : ℕ := kernel_nat% (rowPack 232)

/-- The stored number is `rowPack 232`. -/
theorem entries0232_eq : rowPack 232 = entries0232 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `233` of the mesh, as the kernel computes them. -/
noncomputable def entries0233 : ℕ := kernel_nat% (rowPack 233)

/-- The stored number is `rowPack 233`. -/
theorem entries0233_eq : rowPack 233 = entries0233 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `234` of the mesh, as the kernel computes them. -/
noncomputable def entries0234 : ℕ := kernel_nat% (rowPack 234)

/-- The stored number is `rowPack 234`. -/
theorem entries0234_eq : rowPack 234 = entries0234 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `235` of the mesh, as the kernel computes them. -/
noncomputable def entries0235 : ℕ := kernel_nat% (rowPack 235)

/-- The stored number is `rowPack 235`. -/
theorem entries0235_eq : rowPack 235 = entries0235 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `236` of the mesh, as the kernel computes them. -/
noncomputable def entries0236 : ℕ := kernel_nat% (rowPack 236)

/-- The stored number is `rowPack 236`. -/
theorem entries0236_eq : rowPack 236 = entries0236 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `237` of the mesh, as the kernel computes them. -/
noncomputable def entries0237 : ℕ := kernel_nat% (rowPack 237)

/-- The stored number is `rowPack 237`. -/
theorem entries0237_eq : rowPack 237 = entries0237 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `238` of the mesh, as the kernel computes them. -/
noncomputable def entries0238 : ℕ := kernel_nat% (rowPack 238)

/-- The stored number is `rowPack 238`. -/
theorem entries0238_eq : rowPack 238 = entries0238 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `239` of the mesh, as the kernel computes them. -/
noncomputable def entries0239 : ℕ := kernel_nat% (rowPack 239)

/-- The stored number is `rowPack 239`. -/
theorem entries0239_eq : rowPack 239 = entries0239 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
