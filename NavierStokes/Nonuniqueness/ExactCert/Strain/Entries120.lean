/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests111

/-!
# The rows 960 to 967 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `960` to `967` of the mesh `β_j = j π / 2820`?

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

* `entries0960` to `entries0967` (one example, the November profile): the stored
  numbers.
* `entries0960_eq` to `entries0967_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `960` of the mesh, as the kernel computes them. -/
noncomputable def entries0960 : ℕ := kernel_nat% (rowPack 960)

/-- The stored number is `rowPack 960`. -/
theorem entries0960_eq : rowPack 960 = entries0960 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `961` of the mesh, as the kernel computes them. -/
noncomputable def entries0961 : ℕ := kernel_nat% (rowPack 961)

/-- The stored number is `rowPack 961`. -/
theorem entries0961_eq : rowPack 961 = entries0961 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `962` of the mesh, as the kernel computes them. -/
noncomputable def entries0962 : ℕ := kernel_nat% (rowPack 962)

/-- The stored number is `rowPack 962`. -/
theorem entries0962_eq : rowPack 962 = entries0962 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `963` of the mesh, as the kernel computes them. -/
noncomputable def entries0963 : ℕ := kernel_nat% (rowPack 963)

/-- The stored number is `rowPack 963`. -/
theorem entries0963_eq : rowPack 963 = entries0963 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `964` of the mesh, as the kernel computes them. -/
noncomputable def entries0964 : ℕ := kernel_nat% (rowPack 964)

/-- The stored number is `rowPack 964`. -/
theorem entries0964_eq : rowPack 964 = entries0964 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `965` of the mesh, as the kernel computes them. -/
noncomputable def entries0965 : ℕ := kernel_nat% (rowPack 965)

/-- The stored number is `rowPack 965`. -/
theorem entries0965_eq : rowPack 965 = entries0965 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `966` of the mesh, as the kernel computes them. -/
noncomputable def entries0966 : ℕ := kernel_nat% (rowPack 966)

/-- The stored number is `rowPack 966`. -/
theorem entries0966_eq : rowPack 966 = entries0966 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `967` of the mesh, as the kernel computes them. -/
noncomputable def entries0967 : ℕ := kernel_nat% (rowPack 967)

/-- The stored number is `rowPack 967`. -/
theorem entries0967_eq : rowPack 967 = entries0967 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
