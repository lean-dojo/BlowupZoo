/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests144

/-!
# The rows 1224 to 1231 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1224` to `1231` of the mesh `β_j = j π / 2820`?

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

* `entries1224` to `entries1231` (one example, the November profile): the stored
  numbers.
* `entries1224_eq` to `entries1231_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1224` of the mesh, as the kernel computes them. -/
noncomputable def entries1224 : ℕ := kernel_nat% (rowPack 1224)

/-- The stored number is `rowPack 1224`. -/
theorem entries1224_eq : rowPack 1224 = entries1224 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1225` of the mesh, as the kernel computes them. -/
noncomputable def entries1225 : ℕ := kernel_nat% (rowPack 1225)

/-- The stored number is `rowPack 1225`. -/
theorem entries1225_eq : rowPack 1225 = entries1225 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1226` of the mesh, as the kernel computes them. -/
noncomputable def entries1226 : ℕ := kernel_nat% (rowPack 1226)

/-- The stored number is `rowPack 1226`. -/
theorem entries1226_eq : rowPack 1226 = entries1226 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1227` of the mesh, as the kernel computes them. -/
noncomputable def entries1227 : ℕ := kernel_nat% (rowPack 1227)

/-- The stored number is `rowPack 1227`. -/
theorem entries1227_eq : rowPack 1227 = entries1227 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1228` of the mesh, as the kernel computes them. -/
noncomputable def entries1228 : ℕ := kernel_nat% (rowPack 1228)

/-- The stored number is `rowPack 1228`. -/
theorem entries1228_eq : rowPack 1228 = entries1228 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1229` of the mesh, as the kernel computes them. -/
noncomputable def entries1229 : ℕ := kernel_nat% (rowPack 1229)

/-- The stored number is `rowPack 1229`. -/
theorem entries1229_eq : rowPack 1229 = entries1229 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1230` of the mesh, as the kernel computes them. -/
noncomputable def entries1230 : ℕ := kernel_nat% (rowPack 1230)

/-- The stored number is `rowPack 1230`. -/
theorem entries1230_eq : rowPack 1230 = entries1230 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1231` of the mesh, as the kernel computes them. -/
noncomputable def entries1231 : ℕ := kernel_nat% (rowPack 1231)

/-- The stored number is `rowPack 1231`. -/
theorem entries1231_eq : rowPack 1231 = entries1231 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
