/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests009

/-!
# The rows 144 to 151 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `144` to `151` of the mesh `β_j = j π / 2820`?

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

* `entries0144` to `entries0151` (one example, the November profile): the stored
  numbers.
* `entries0144_eq` to `entries0151_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `144` of the mesh, as the kernel computes them. -/
noncomputable def entries0144 : ℕ := kernel_nat% (rowPack 144)

/-- The stored number is `rowPack 144`. -/
theorem entries0144_eq : rowPack 144 = entries0144 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `145` of the mesh, as the kernel computes them. -/
noncomputable def entries0145 : ℕ := kernel_nat% (rowPack 145)

/-- The stored number is `rowPack 145`. -/
theorem entries0145_eq : rowPack 145 = entries0145 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `146` of the mesh, as the kernel computes them. -/
noncomputable def entries0146 : ℕ := kernel_nat% (rowPack 146)

/-- The stored number is `rowPack 146`. -/
theorem entries0146_eq : rowPack 146 = entries0146 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `147` of the mesh, as the kernel computes them. -/
noncomputable def entries0147 : ℕ := kernel_nat% (rowPack 147)

/-- The stored number is `rowPack 147`. -/
theorem entries0147_eq : rowPack 147 = entries0147 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `148` of the mesh, as the kernel computes them. -/
noncomputable def entries0148 : ℕ := kernel_nat% (rowPack 148)

/-- The stored number is `rowPack 148`. -/
theorem entries0148_eq : rowPack 148 = entries0148 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `149` of the mesh, as the kernel computes them. -/
noncomputable def entries0149 : ℕ := kernel_nat% (rowPack 149)

/-- The stored number is `rowPack 149`. -/
theorem entries0149_eq : rowPack 149 = entries0149 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `150` of the mesh, as the kernel computes them. -/
noncomputable def entries0150 : ℕ := kernel_nat% (rowPack 150)

/-- The stored number is `rowPack 150`. -/
theorem entries0150_eq : rowPack 150 = entries0150 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `151` of the mesh, as the kernel computes them. -/
noncomputable def entries0151 : ℕ := kernel_nat% (rowPack 151)

/-- The stored number is `rowPack 151`. -/
theorem entries0151_eq : rowPack 151 = entries0151 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
