/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests008

/-!
# The rows 136 to 143 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `136` to `143` of the mesh `β_j = j π / 2820`?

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

* `entries0136` to `entries0143` (one example, the November profile): the stored
  numbers.
* `entries0136_eq` to `entries0143_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `136` of the mesh, as the kernel computes them. -/
noncomputable def entries0136 : ℕ := kernel_nat% (rowPack 136)

/-- The stored number is `rowPack 136`. -/
theorem entries0136_eq : rowPack 136 = entries0136 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `137` of the mesh, as the kernel computes them. -/
noncomputable def entries0137 : ℕ := kernel_nat% (rowPack 137)

/-- The stored number is `rowPack 137`. -/
theorem entries0137_eq : rowPack 137 = entries0137 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `138` of the mesh, as the kernel computes them. -/
noncomputable def entries0138 : ℕ := kernel_nat% (rowPack 138)

/-- The stored number is `rowPack 138`. -/
theorem entries0138_eq : rowPack 138 = entries0138 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `139` of the mesh, as the kernel computes them. -/
noncomputable def entries0139 : ℕ := kernel_nat% (rowPack 139)

/-- The stored number is `rowPack 139`. -/
theorem entries0139_eq : rowPack 139 = entries0139 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `140` of the mesh, as the kernel computes them. -/
noncomputable def entries0140 : ℕ := kernel_nat% (rowPack 140)

/-- The stored number is `rowPack 140`. -/
theorem entries0140_eq : rowPack 140 = entries0140 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `141` of the mesh, as the kernel computes them. -/
noncomputable def entries0141 : ℕ := kernel_nat% (rowPack 141)

/-- The stored number is `rowPack 141`. -/
theorem entries0141_eq : rowPack 141 = entries0141 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `142` of the mesh, as the kernel computes them. -/
noncomputable def entries0142 : ℕ := kernel_nat% (rowPack 142)

/-- The stored number is `rowPack 142`. -/
theorem entries0142_eq : rowPack 142 = entries0142 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `143` of the mesh, as the kernel computes them. -/
noncomputable def entries0143 : ℕ := kernel_nat% (rowPack 143)

/-- The stored number is `rowPack 143`. -/
theorem entries0143_eq : rowPack 143 = entries0143 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
