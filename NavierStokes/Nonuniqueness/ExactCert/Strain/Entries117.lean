/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests108

/-!
# The rows 936 to 943 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `936` to `943` of the mesh `β_j = j π / 2820`?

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

* `entries0936` to `entries0943` (one example, the November profile): the stored
  numbers.
* `entries0936_eq` to `entries0943_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `936` of the mesh, as the kernel computes them. -/
noncomputable def entries0936 : ℕ := kernel_nat% (rowPack 936)

/-- The stored number is `rowPack 936`. -/
theorem entries0936_eq : rowPack 936 = entries0936 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `937` of the mesh, as the kernel computes them. -/
noncomputable def entries0937 : ℕ := kernel_nat% (rowPack 937)

/-- The stored number is `rowPack 937`. -/
theorem entries0937_eq : rowPack 937 = entries0937 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `938` of the mesh, as the kernel computes them. -/
noncomputable def entries0938 : ℕ := kernel_nat% (rowPack 938)

/-- The stored number is `rowPack 938`. -/
theorem entries0938_eq : rowPack 938 = entries0938 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `939` of the mesh, as the kernel computes them. -/
noncomputable def entries0939 : ℕ := kernel_nat% (rowPack 939)

/-- The stored number is `rowPack 939`. -/
theorem entries0939_eq : rowPack 939 = entries0939 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `940` of the mesh, as the kernel computes them. -/
noncomputable def entries0940 : ℕ := kernel_nat% (rowPack 940)

/-- The stored number is `rowPack 940`. -/
theorem entries0940_eq : rowPack 940 = entries0940 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `941` of the mesh, as the kernel computes them. -/
noncomputable def entries0941 : ℕ := kernel_nat% (rowPack 941)

/-- The stored number is `rowPack 941`. -/
theorem entries0941_eq : rowPack 941 = entries0941 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `942` of the mesh, as the kernel computes them. -/
noncomputable def entries0942 : ℕ := kernel_nat% (rowPack 942)

/-- The stored number is `rowPack 942`. -/
theorem entries0942_eq : rowPack 942 = entries0942 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `943` of the mesh, as the kernel computes them. -/
noncomputable def entries0943 : ℕ := kernel_nat% (rowPack 943)

/-- The stored number is `rowPack 943`. -/
theorem entries0943_eq : rowPack 943 = entries0943 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
