/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests014

/-!
# The rows 184 to 191 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `184` to `191` of the mesh `β_j = j π / 2820`?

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

* `entries0184` to `entries0191` (one example, the November profile): the stored
  numbers.
* `entries0184_eq` to `entries0191_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `184` of the mesh, as the kernel computes them. -/
noncomputable def entries0184 : ℕ := kernel_nat% (rowPack 184)

/-- The stored number is `rowPack 184`. -/
theorem entries0184_eq : rowPack 184 = entries0184 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `185` of the mesh, as the kernel computes them. -/
noncomputable def entries0185 : ℕ := kernel_nat% (rowPack 185)

/-- The stored number is `rowPack 185`. -/
theorem entries0185_eq : rowPack 185 = entries0185 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `186` of the mesh, as the kernel computes them. -/
noncomputable def entries0186 : ℕ := kernel_nat% (rowPack 186)

/-- The stored number is `rowPack 186`. -/
theorem entries0186_eq : rowPack 186 = entries0186 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `187` of the mesh, as the kernel computes them. -/
noncomputable def entries0187 : ℕ := kernel_nat% (rowPack 187)

/-- The stored number is `rowPack 187`. -/
theorem entries0187_eq : rowPack 187 = entries0187 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `188` of the mesh, as the kernel computes them. -/
noncomputable def entries0188 : ℕ := kernel_nat% (rowPack 188)

/-- The stored number is `rowPack 188`. -/
theorem entries0188_eq : rowPack 188 = entries0188 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `189` of the mesh, as the kernel computes them. -/
noncomputable def entries0189 : ℕ := kernel_nat% (rowPack 189)

/-- The stored number is `rowPack 189`. -/
theorem entries0189_eq : rowPack 189 = entries0189 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `190` of the mesh, as the kernel computes them. -/
noncomputable def entries0190 : ℕ := kernel_nat% (rowPack 190)

/-- The stored number is `rowPack 190`. -/
theorem entries0190_eq : rowPack 190 = entries0190 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `191` of the mesh, as the kernel computes them. -/
noncomputable def entries0191 : ℕ := kernel_nat% (rowPack 191)

/-- The stored number is `rowPack 191`. -/
theorem entries0191_eq : rowPack 191 = entries0191 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
