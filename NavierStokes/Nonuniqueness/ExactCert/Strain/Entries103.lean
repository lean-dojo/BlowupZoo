/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests094

/-!
# The rows 824 to 831 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `824` to `831` of the mesh `β_j = j π / 2820`?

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

* `entries0824` to `entries0831` (one example, the November profile): the stored
  numbers.
* `entries0824_eq` to `entries0831_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `824` of the mesh, as the kernel computes them. -/
noncomputable def entries0824 : ℕ := kernel_nat% (rowPack 824)

/-- The stored number is `rowPack 824`. -/
theorem entries0824_eq : rowPack 824 = entries0824 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `825` of the mesh, as the kernel computes them. -/
noncomputable def entries0825 : ℕ := kernel_nat% (rowPack 825)

/-- The stored number is `rowPack 825`. -/
theorem entries0825_eq : rowPack 825 = entries0825 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `826` of the mesh, as the kernel computes them. -/
noncomputable def entries0826 : ℕ := kernel_nat% (rowPack 826)

/-- The stored number is `rowPack 826`. -/
theorem entries0826_eq : rowPack 826 = entries0826 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `827` of the mesh, as the kernel computes them. -/
noncomputable def entries0827 : ℕ := kernel_nat% (rowPack 827)

/-- The stored number is `rowPack 827`. -/
theorem entries0827_eq : rowPack 827 = entries0827 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `828` of the mesh, as the kernel computes them. -/
noncomputable def entries0828 : ℕ := kernel_nat% (rowPack 828)

/-- The stored number is `rowPack 828`. -/
theorem entries0828_eq : rowPack 828 = entries0828 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `829` of the mesh, as the kernel computes them. -/
noncomputable def entries0829 : ℕ := kernel_nat% (rowPack 829)

/-- The stored number is `rowPack 829`. -/
theorem entries0829_eq : rowPack 829 = entries0829 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `830` of the mesh, as the kernel computes them. -/
noncomputable def entries0830 : ℕ := kernel_nat% (rowPack 830)

/-- The stored number is `rowPack 830`. -/
theorem entries0830_eq : rowPack 830 = entries0830 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `831` of the mesh, as the kernel computes them. -/
noncomputable def entries0831 : ℕ := kernel_nat% (rowPack 831)

/-- The stored number is `rowPack 831`. -/
theorem entries0831_eq : rowPack 831 = entries0831 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
