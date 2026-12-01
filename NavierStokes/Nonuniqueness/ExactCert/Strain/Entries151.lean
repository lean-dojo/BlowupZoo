/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests142

/-!
# The rows 1208 to 1215 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1208` to `1215` of the mesh `β_j = j π / 2820`?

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

* `entries1208` to `entries1215` (one example, the November profile): the stored
  numbers.
* `entries1208_eq` to `entries1215_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1208` of the mesh, as the kernel computes them. -/
noncomputable def entries1208 : ℕ := kernel_nat% (rowPack 1208)

/-- The stored number is `rowPack 1208`. -/
theorem entries1208_eq : rowPack 1208 = entries1208 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1209` of the mesh, as the kernel computes them. -/
noncomputable def entries1209 : ℕ := kernel_nat% (rowPack 1209)

/-- The stored number is `rowPack 1209`. -/
theorem entries1209_eq : rowPack 1209 = entries1209 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1210` of the mesh, as the kernel computes them. -/
noncomputable def entries1210 : ℕ := kernel_nat% (rowPack 1210)

/-- The stored number is `rowPack 1210`. -/
theorem entries1210_eq : rowPack 1210 = entries1210 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1211` of the mesh, as the kernel computes them. -/
noncomputable def entries1211 : ℕ := kernel_nat% (rowPack 1211)

/-- The stored number is `rowPack 1211`. -/
theorem entries1211_eq : rowPack 1211 = entries1211 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1212` of the mesh, as the kernel computes them. -/
noncomputable def entries1212 : ℕ := kernel_nat% (rowPack 1212)

/-- The stored number is `rowPack 1212`. -/
theorem entries1212_eq : rowPack 1212 = entries1212 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1213` of the mesh, as the kernel computes them. -/
noncomputable def entries1213 : ℕ := kernel_nat% (rowPack 1213)

/-- The stored number is `rowPack 1213`. -/
theorem entries1213_eq : rowPack 1213 = entries1213 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1214` of the mesh, as the kernel computes them. -/
noncomputable def entries1214 : ℕ := kernel_nat% (rowPack 1214)

/-- The stored number is `rowPack 1214`. -/
theorem entries1214_eq : rowPack 1214 = entries1214 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1215` of the mesh, as the kernel computes them. -/
noncomputable def entries1215 : ℕ := kernel_nat% (rowPack 1215)

/-- The stored number is `rowPack 1215`. -/
theorem entries1215_eq : rowPack 1215 = entries1215 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
