/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests018

/-!
# The rows 216 to 223 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `216` to `223` of the mesh `β_j = j π / 2820`?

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

* `entries0216` to `entries0223` (one example, the November profile): the stored
  numbers.
* `entries0216_eq` to `entries0223_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `216` of the mesh, as the kernel computes them. -/
noncomputable def entries0216 : ℕ := kernel_nat% (rowPack 216)

/-- The stored number is `rowPack 216`. -/
theorem entries0216_eq : rowPack 216 = entries0216 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `217` of the mesh, as the kernel computes them. -/
noncomputable def entries0217 : ℕ := kernel_nat% (rowPack 217)

/-- The stored number is `rowPack 217`. -/
theorem entries0217_eq : rowPack 217 = entries0217 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `218` of the mesh, as the kernel computes them. -/
noncomputable def entries0218 : ℕ := kernel_nat% (rowPack 218)

/-- The stored number is `rowPack 218`. -/
theorem entries0218_eq : rowPack 218 = entries0218 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `219` of the mesh, as the kernel computes them. -/
noncomputable def entries0219 : ℕ := kernel_nat% (rowPack 219)

/-- The stored number is `rowPack 219`. -/
theorem entries0219_eq : rowPack 219 = entries0219 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `220` of the mesh, as the kernel computes them. -/
noncomputable def entries0220 : ℕ := kernel_nat% (rowPack 220)

/-- The stored number is `rowPack 220`. -/
theorem entries0220_eq : rowPack 220 = entries0220 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `221` of the mesh, as the kernel computes them. -/
noncomputable def entries0221 : ℕ := kernel_nat% (rowPack 221)

/-- The stored number is `rowPack 221`. -/
theorem entries0221_eq : rowPack 221 = entries0221 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `222` of the mesh, as the kernel computes them. -/
noncomputable def entries0222 : ℕ := kernel_nat% (rowPack 222)

/-- The stored number is `rowPack 222`. -/
theorem entries0222_eq : rowPack 222 = entries0222 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `223` of the mesh, as the kernel computes them. -/
noncomputable def entries0223 : ℕ := kernel_nat% (rowPack 223)

/-- The stored number is `rowPack 223`. -/
theorem entries0223_eq : rowPack 223 = entries0223 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
